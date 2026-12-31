import VerifiedRisch.FactorKt
import VerifiedRisch.ParamField

/-!
# Other codes for the same field

`RischOps.recode`: procedures for one type of codes from those for another, given maps in both directions that keep the values (`RischField.recode`,
`FacCl.recode`). So a program can be proved for simple codes and run on fast ones (`FlatTower`).
-/

open Polynomial Differential

namespace VerifiedRisch

/-! ### Another type of codes -/

section Recode

variable {β γ : Type*}

/-- The answer in other codes. -/
def IntResult.recode (g : β → γ) : IntResult β → IntResult γ
  | .elem a l => .elem (g a) (l.map fun t ↦ ⟨t.R.map g, t.C.map g, t.S.map g⟩)
  | .nonElem => .nonElem

/-- **The procedures `P` for the codes `γ`**, with the field operations `O`. -/
def RischOps.recode (P : RischOps β) (O : COps γ) (f : γ → β) (g : β → γ) : RischOps γ where
  O := O
  integrate a := (P.integrate (f a)).recode g
  prde a bs := let r := P.prde (f a) (bs.map f); (r.1.map g, r.2.map (·.map g))
  logDerivRel a ws := (P.logDerivRel (f a) (ws.map f)).map fun r ↦ (r.1, r.2.1, g r.2.2)
  intRoots p := P.intRoots (p.map f)
  ratRoots p := P.ratRoots (p.map f)
  ratNull n rows := P.ratNull n (rows.map (·.map f))
  cRoots p := (P.cRoots (p.map f)).map g

universe u

variable {K : Type u} [Field K] [Differential K] {O : COps γ} {f : γ → β} {g : β → γ}

section

variable {O₁ : COps β} {M : CField β K O₁} {M' : CField γ K O}

lemma toPoly_recode (hf : ∀ a, M.sem (f a) = M'.sem a) : ∀ p : GPoly γ, GPoly.toPoly M (p.map f) = GPoly.toPoly M' p
  | [] => rfl
  | a :: p => by rw [List.map_cons, GPoly.toPoly_cons, GPoly.toPoly_cons, hf, toPoly_recode hf p]

lemma map_sem_recode (hf : ∀ a, M.sem (f a) = M'.sem a) (l : List γ) : (l.map f).map M.sem = l.map M'.sem := by
  rw [List.map_map]; exact List.map_congr_left fun a _ ↦ hf a

/-- The factors in other codes. -/
theorem FacCl.recode {fac : GPoly β → List (GPoly β)} (h : FacCl M fac) (hf : ∀ a, M.sem (f a) = M'.sem a) (hg : ∀ b, M'.sem (g b) = M.sem b) :
    FacCl M' fun p ↦ (fac (p.map f)).map (·.map g) where
  monic p q hq := by
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    rw [toPoly_recode hg]; exact h.monic _ q' hq'
  irr p q hq := by
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    rw [toPoly_recode hg]; exact h.irr _ q' hq'
  dvd p q hq := by
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    rw [toPoly_recode hg, ← toPoly_recode hf]; exact h.dvd _ q' hq'
  complete p hp k h1 h2 h3 := by
    obtain ⟨q, hq, rfl⟩ := h.complete (p.map f) (by rwa [toPoly_recode hf]) k h1 h2 (by rwa [toPoly_recode hf])
    exact ⟨_, List.mem_map_of_mem hq, toPoly_recode hg q⟩

end

/-- **The procedures for the other codes are right.** -/
noncomputable def RischField.recode [CharZero K] {P : RischOps β} (R : RischField K P) (M' : CField γ K O) (hf : ∀ a, R.M.sem (f a) = M'.sem a)
    (hg : ∀ b, M'.sem (g b) = R.M.sem b) : RischField K (P.recode O f g) where
  M := M'
  integrate_spec a := by
    have h := R.integrate_spec (f a)
    show IntSpec _ _ _ ((P.integrate (f a)).recode g)
    rw [hf] at h
    cases hr : P.integrate (f a) with
    | nonElem => rw [hr] at h; exact h
    | elem b l =>
      rw [hr] at h
      simp only [IntResult.recode, IntSpec, List.map_map, hg]
      rw [IntSpec] at h
      have e : (fun t : LogTerm β ↦ (⟨GPoly.toPoly M' (t.R.map g), GPoly.toPoly M' (t.C.map g), GPoly.toPoly M' (t.S.map g)⟩ : LogPoly K)) =
          fun t ↦ ⟨GPoly.toPoly R.M t.R, GPoly.toPoly R.M t.C, GPoly.toPoly R.M t.S⟩ := by simp only [toPoly_recode hg]
      exact (congrArg (fun k ↦ Holds (M'.sem a) (R.M.sem b) (l.map k)) e).mpr h
  prde_spec a bs := by
    have h := R.prde_spec (f a) (bs.map f)
    rw [hf, map_sem_recode hf] at h
    simp only [RischOps.recode, map_sem_recode hg]
    convert h using 1
    rw [List.map_map]
    exact List.map_congr_left fun ρ _ ↦ map_sem_recode hg ρ
  ldrOk := R.ldrOk
  ldrOk_add := R.ldrOk_add
  ldrOk_csmul := R.ldrOk_csmul
  ldrOk_deriv := R.ldrOk_deriv
  ldrOk_logDeriv := R.ldrOk_logDeriv
  logDerivRel_spec a ws h := by
    have h1 := R.logDerivRel_spec (f a) (ws.map f) fun w hw ↦ by
      obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hw
      rw [hf]; exact h w' hw'
    rw [hf, map_sem_recode hf] at h1
    simp only [RischOps.recode, Option.map_map]
    convert h1 using 2
    exact funext fun r ↦ by simp only [Function.comp, hg]
  intRoots_spec p h h0 n := by
    have e : GPoly.toPoly (O := (P.recode O f g).O) M' p = GPoly.toPoly R.M (p.map f) := (toPoly_recode hf p).symm
    rw [e] at h0 ⊢
    refine R.intRoots_spec _ (fun a ha ↦ ?_) h0 n
    obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
    rw [hf]; exact h a' ha'
  ratRoots_spec p h0 r := by
    have e : GPoly.toPoly (O := (P.recode O f g).O) M' p = GPoly.toPoly R.M (p.map f) := (toPoly_recode hf p).symm
    rw [e] at h0 ⊢
    exact R.ratRoots_spec _ h0 r
  ratNull_spec N rows := by
    have h := R.ratNull_spec N (rows.map (·.map f))
    rw [List.map_map] at h
    have e : rows.map ((fun ρ ↦ ρ.map R.M.sem) ∘ (·.map f)) = rows.map fun ρ ↦ ρ.map M'.sem := List.map_congr_left fun ρ _ ↦ map_sem_recode hf ρ
    rwa [e] at h
  cRoots_spec p h h0 := by
    have e : GPoly.toPoly (O := (P.recode O f g).O) M' p = GPoly.toPoly R.M (p.map f) := (toPoly_recode hf p).symm
    rw [e] at h0 ⊢
    obtain ⟨h1, h2⟩ := R.cRoots_spec _ (fun a ha ↦ by
      obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
      rw [hf]; exact h a' ha') h0
    refine ⟨fun u hu ↦ ?_, fun c hc hc' ↦ ?_⟩
    · obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hu
      rw [hg]; exact h1 u' hu'
    · obtain ⟨u, hu, rfl⟩ := h2 c hc hc'
      exact ⟨g u, List.mem_map_of_mem hu, hg u⟩

end Recode

end VerifiedRisch
