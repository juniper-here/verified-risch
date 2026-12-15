import VerifiedRisch.RdeSpan
import VerifiedRisch.RdeRows
import VerifiedRisch.CurveNoConst

/-!
# The Risch equation on the curve meets its specification

`prdeCurve_spec`: for every `a` and `bs`, `prdeCurve a bs` meets `PRDESpec`: the solutions of
`y′ + a y = Σ cᵢ bᵢ` with constant `cᵢ` are exactly `y = Σ dⱼ hⱼ` over the basis `hsCode`, with
constant `dⱼ` meeting the rows `kRows`.

* A solution is a combination of the basis (`ansatz_LC`), and constants of `L` come from `K`
  (`const_LC`);
* the rows hold at `(c, d)` exactly when `Σ dⱼ (hⱼ′ + a hⱼ) − Σ cᵢ bᵢ = 0` (`kRows_iff`,
  `cols_sum`), and that is `y′ + a y − Σ cᵢ bᵢ` for `y = Σ dⱼ hⱼ`.
-/

open Polynomial CPoly Differential

set_option linter.unusedSectionVars false

namespace VerifiedRisch

lemma deriv_combo_const {K : Type*} [CommRing K] [Differential K] :
    ∀ cs bs : List K, (∀ c ∈ cs, c′ = 0) → (combo cs bs)′ = combo cs (bs.map (·′))
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp [combo]
  | c :: cs, b :: bs, h => by
    rw [combo_cons, List.map_cons, combo_cons, map_add, Derivation.leibniz,
      h c (List.mem_cons_self ..), deriv_combo_const cs bs fun c hc ↦ h c (List.mem_cons_of_mem _ hc)]
    simp

lemma combo_lin {K : Type*} [CommRing K] [Differential K] (a : K) :
    ∀ ds hs : List K, combo ds (hs.map fun h ↦ h′ + a * h) = combo ds (hs.map (·′)) + a * combo ds hs
  | [], _ => by simp
  | _ :: _, [] => by simp [combo]
  | d :: ds, h :: hs => by
    rw [List.map_cons, combo_cons, List.map_cons, combo_cons, combo_cons, combo_lin a ds hs]
    ring

lemma exists_map_of_forall {A B : Type*} (g : A → B) :
    ∀ l : List B, (∀ b ∈ l, ∃ a, b = g a) → ∃ la : List A, l = la.map g
  | [], _ => ⟨[], rfl⟩
  | b :: l, h => by
    obtain ⟨a, rfl⟩ := h b (List.mem_cons_self ..)
    obtain ⟨la, rfl⟩ := exists_map_of_forall g l fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
    exact ⟨a :: la, rfl⟩

namespace CurveBar

open Nf

variable {f : CPoly ℚ} [Fact (Irreducible (toPoly f))] {C0 : Curves.CurveProb (NFC.NF f)}
  [Fact (Irreducible (FX f C0))] [Fact (FX f C0).Monic] [Fact (Irreducible (FbarX f C0))]

/-- **Constants of the curve come from `K`.** -/
lemma const_LC (c : LC f C0) (hc : c′ = 0) : ∃ k : NFK.NF f, c = algebraMap (NFK.NF f) (LC f C0) k := by
  obtain ⟨r, rfl⟩ := curve_hconst f C0 c hc
  have hr : r′ = 0 := by
    rw [deriv_algebraMap] at hc
    exact (algebraMap (RatFunc (NFK.NF f)) (LC f C0)).injective (by rw [hc, map_zero])
  obtain ⟨k, rfl⟩ := ratFunc_const_nf r hr
  exact ⟨k, (IsScalarTower.algebraMap_apply _ _ _ _).symm⟩

lemma getD_map_hom (g : NFK.NF f →+* LC f C0) (l : List (NFK.NF f)) (j : ℕ) :
    (l.map g).getD j 0 = g (l.getD j 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases l[j]? <;> simp

variable (hS : C0.shapeOK = true)

local notation "am" => algebraMap (NFK.NF f) (LC f C0)

/-- The columns, combined with `(c, d)`: `Σ dⱼ (hⱼ′ + a hⱼ) − Σ cᵢ bᵢ`. -/
lemma cols_sum (a : GPoly (GFrac (NFK.NF f))) (bs : List (GPoly (GFrac (NFK.NF f))))
    (κs δs : List (NFK.NF f)) (hκ : κs.length = bs.length)
    (hδ : δs.length = (hsCode f C0 hS a bs).length) :
    ∑ j ∈ Finset.range (colsCode f C0 hS a bs).length,
        (ML f C0).sem ((colsCode f C0 hS a bs).getD j []) * am ((κs ++ δs).getD j 0) =
      -combo (κs.map am) (bs.map (ML f C0).sem) +
        ((combo (δs.map am) ((hsCode f C0 hS a bs).map (ML f C0).sem))′ +
          (ML f C0).sem a * combo (δs.map am) ((hsCode f C0 hS a bs).map (ML f C0).sem)) := by
  have hlen : ((κs ++ δs).map am).length ≤ (colsCode f C0 hS a bs).length := by
    simp [colsCode, hκ, hδ]
  have h1 : ∑ j ∈ Finset.range (colsCode f C0 hS a bs).length,
      (ML f C0).sem ((colsCode f C0 hS a bs).getD j []) * am ((κs ++ δs).getD j 0) =
      combo ((colsCode f C0 hS a bs).map (ML f C0).sem) ((κs ++ δs).map am) := by
    rw [combo_eq_dotN _ _ _ hlen, dotN]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [getD_map_sem (ML f C0), getD_map_hom]
    rfl
  rw [h1, colsCode, List.map_append, List.map_append, combo_append _ _ (by simp [hκ]),
    List.map_map, List.map_map]
  have h2 : (ML f C0).sem ∘ (OL f C0).neg = Neg.neg ∘ (ML f C0).sem :=
    funext fun b ↦ (ML f C0).sem_neg b
  have h3 : ((ML f C0).sem ∘ fun h ↦ (OL f C0).add ((OL f C0).deriv h) ((OL f C0).mul a h)) =
      (fun h ↦ h′ + (ML f C0).sem a * h) ∘ (ML f C0).sem :=
    funext fun h ↦ by
      simp only [Function.comp_apply]
      rw [(ML f C0).sem_add, (ML f C0).sem_deriv, (ML f C0).sem_mul]
  rw [h2, h3, ← List.map_map, ← List.map_map, combo_map_neg, combo_comm _ (κs.map am),
    combo_comm _ (δs.map am), combo_lin, deriv_combo_const _ _ fun c hc ↦ by
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hc
      exact nfL_deriv f C0 k]

/-- **The Risch equation on the curve meets its specification.** -/
theorem prdeCurve_spec (habs : AbsIrr f C0) [Fact (FbarX f C0).Monic]
    (a : GPoly (GFrac (NFK.NF f))) (bs : List (GPoly (GFrac (NFK.NF f)))) :
    PRDESpec ((ML f C0).sem a) (bs.map (ML f C0).sem)
      ((prdeCurve f C0 hS a bs).1.map (ML f C0).sem)
      ((prdeCurve f C0 hS a bs).2.map fun ρ ↦ ρ.map (ML f C0).sem) := by
  have hrows : (prdeCurve f C0 hS a bs).2.map (fun ρ ↦ ρ.map (ML f C0).sem) =
      (kRows f C0 hS a bs).map (·.map am) := by
    simp only [prdeCurve, List.map_map]
    refine List.map_congr_left fun ρ _ ↦ ?_
    simp only [Function.comp_apply, List.map_map]
    exact List.map_congr_left fun c _ ↦ sem_constL f C0 c
  change PRDESpec _ _ ((hsCode f C0 hS a bs).map (ML f C0).sem) _
  rw [hrows]
  have hrow : ∀ κs δs : List (NFK.NF f), κs.length = bs.length →
      δs.length = (hsCode f C0 hS a bs).length →
      ((∀ ρ ∈ (kRows f C0 hS a bs).map (·.map am), combo ρ (κs.map am ++ δs.map am) = 0) ↔
        combo (κs.map am) (bs.map (ML f C0).sem) =
          (combo (δs.map am) ((hsCode f C0 hS a bs).map (ML f C0).sem))′ +
            (ML f C0).sem a * combo (δs.map am) ((hsCode f C0 hS a bs).map (ML f C0).sem)) := by
    intro κs δs hκ hδ
    have hN : (κs ++ δs).length ≤ (colsCode f C0 hS a bs).length := by
      simp [colsCode, hκ, hδ]
    have e1 : ∀ row : List (NFK.NF f), combo (row.map am) (κs.map am ++ δs.map am) = 0 ↔
        ∑ j ∈ Finset.range (colsCode f C0 hS a bs).length,
          (nfRischField f).M.sem (row.getD j (nfOps f).O.zero) * (κs ++ δs).getD j 0 = 0 := by
      intro row
      rw [← List.map_append, ← map_combo, map_eq_zero_iff _ (RingHom.injective am),
        combo_eq_dotN _ _ _ hN]
      rfl
    rw [List.forall_mem_map]
    simp only [e1]
    rw [kRows_iff f C0 hS a bs (fun j ↦ (κs ++ δs).getD j 0), cols_sum hS a bs κs δs hκ hδ,
      neg_add_eq_zero]
  intro y cs hlen hcs
  obtain ⟨κs, rfl⟩ := exists_map_of_forall am cs fun c hc ↦ const_LC c (hcs c hc)
  have hκ : κs.length = bs.length := by simpa using hlen
  constructor
  · intro hE
    obtain ⟨δs, hδ, rfl⟩ := ansatz_LC hS habs a bs κs y hE
    refine ⟨δs.map am, by simpa using hδ, fun d hd ↦ ?_, rfl, (hrow κs δs hκ hδ).2 hE.symm⟩
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hd
    exact nfL_deriv f C0 k
  · rintro ⟨ds, hdlen, hds, rfl, hr⟩
    obtain ⟨δs, rfl⟩ := exists_map_of_forall am ds fun d hd ↦ const_LC d (hds d hd)
    have hδ : δs.length = (hsCode f C0 hS a bs).length := by simpa using hdlen
    exact ((hrow κs δs hκ hδ).1 hr).symm

end CurveBar

end VerifiedRisch
