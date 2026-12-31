import VerifiedRisch.FlatRoots
import VerifiedRisch.FlatLazy

/-!
# The constant tower with fractions in all atoms at once

`Tower.flat` is the field of a tower of constants with the codes `Fl`: the field and its embedding into `ℂ` are those of `Tower.level`, whose codes are nested
fractions, one level for each parameter. The first atoms are the roots of `C` (`Base`), then come the parameters of the tower. `Tower.lazy` is the same field with the codes
`Lz`, which are worked out when they are needed.
-/

open Polynomial Differential

namespace VerifiedRisch.CTower

open FKt Flat AntiderivCheck

variable {β : Type}

/-- **The procedures**: those for `C` in the atoms, and one step for each parameter. -/
def flatOps (D : Base β) (P : RischOps β) : (r : ℕ) → RischOps (Fl D.R (D.R.length + r))
  | 0 => P.recode (Flat.ops D.R D.R.length) (fun a ↦ D.out P.O a.1) fun c ↦ .ofPoly (D.inn c)
  | r + 1 => Flat.param (flatOps D P r)

/-- The factors of polynomials. -/
def flatFac (D : Base β) (P : RischOps β) (fac : GPoly β → List (GPoly β)) : (r : ℕ) → GPoly (Fl D.R (D.R.length + r)) → List (GPoly (Fl D.R (D.R.length + r)))
  | 0 => fun p ↦ (fac (p.map fun a ↦ D.out P.O a.1)).map (·.map fun c ↦ .ofPoly (D.inn c))
  | r + 1 => fun p ↦ (facKt (Flat.ops D.R (D.R.length + r)) (flatFac D P fac r) (p.map split)).map (·.map join)

/-- A nested fraction as one fraction. -/
def flatOf (D : Base β) : (r : ℕ) → PT β r → Fl D.R (D.R.length + r)
  | 0, c => .ofPoly (D.inn c)
  | r + 1, c => join (List.map (flatOf D r) c.1, List.map (flatOf D r) c.2)

/-- The complex values of the atoms: the roots, then the parameters. -/
noncomputable def atomVal {P : RischOps β} (D : Base β) (M0 : Model P) (w : ℕ → ℂ) (r j : ℕ) : ℂ :=
  if j < D.R.length then M0.ev (D.val M0.R.M j) else if j < D.R.length + r then w (j - D.R.length) else 0

section

variable {P : RischOps β}

/-- What is needed of the procedures `R'` for the fractions, on the field of `M`. -/
structure FlatOk (D : Base β) (M0 : Model P) (w : ℕ → ℂ) (fac : GPoly β → List (GPoly β)) {r : ℕ} (M : Model (CTower.ops P r))
    (R' : RischField M.K (flatOps D P r)) (g : ℕ → M.K) : Prop where
  vals : Vals D.R (D.R.length + r) g
  sem : ∀ a : Fl D.R (D.R.length + r), R'.M.sem a = Flat.ev g a.1
  ok : ∀ a, R'.ldrOk a
  fac : FacCl R'.M (flatFac D P fac r)
  of_sem : ∀ c, R'.M.sem (flatOf D r c) = M.R.M.sem c
  atom : ∀ j, M.ev (g j) = atomVal D M0 w r j

lemma flatOps_O (D : Base β) (P : RischOps β) : ∀ r, (flatOps D P r).O = Flat.ops D.R (D.R.length + r)
  | 0 => rfl
  | _ + 1 => rfl

/-- One more parameter. -/
lemma FlatOk.step {D : Base β} {M0 : Model P} {w : ℕ → ℂ} {fac : GPoly β → List (GPoly β)} {r : ℕ} {M : Model (CTower.ops P r)}
    {R' : RischField M.K (flatOps D P r)} {g : ℕ → M.K} (H : FlatOk D M0 w fac M R' g) (hv : ∀ p : M.K[X], p ≠ 0 → p.eval₂ M.ev (w r) ≠ 0) :
    ∃ (R₁ : RischField (M.param (w r) hv).K (flatOps D P (r + 1))) (g₁ : ℕ → (M.param (w r) hv).K), FlatOk (r := r + 1) D M0 w fac (M.param (w r) hv) R₁ g₁ := by
  have hN := Nat.le_add_right D.R.length r
  obtain ⟨R₁, e1, e2, e4, e3⟩ := param_spec H.vals hN M.hK (flatOps_O D P r) R' H.sem
  refine ⟨R₁, Flat.ext (algebraMap M.K (RatFunc M.K)) RatFunc.X (D.R.length + r) g, H.vals.param hN, e1, e2, e3 H.fac, fun c ↦ ?_, fun j ↦ ?_⟩
  · refine (e4 _).trans ?_
    show GFrac.sem R'.M (List.map (flatOf D r) (Prod.fst c), List.map (flatOf D r) (Prod.snd c)) = GFrac.sem M.R.M (Prod.fst c, Prod.snd c)
    rw [GFrac.sem, GFrac.sem, toPoly_recode H.of_sem, toPoly_recode H.of_sem]
  · let φ : RatFunc M.K →+* ℂ := (M.param (w r) hv).ev
    have h0 : ∀ p : M.K[X], φ (algebraMap M.K[X] (RatFunc M.K) p) = p.eval₂ M.ev (w r) := fun p ↦ by
      have := RatFunc.liftRingHom_apply_div (eval₂RingHom M.ev (w r)) (show _ ≤ (nonZeroDivisors ℂ).comap _ from
        fun p hp ↦ mem_nonZeroDivisors_of_ne_zero (hv p (nonZeroDivisors.ne_zero hp))) p 1
      rwa [map_one, map_one, div_one, div_one] at this
    have h1 : ∀ a : M.K, φ (algebraMap M.K (RatFunc M.K) a) = M.ev a := fun a ↦ by
      have := h0 (C a)
      rwa [eval₂_C, RatFunc.algebraMap_C] at this
    have h2 : φ RatFunc.X = w r := by
      have := h0 X
      rwa [eval₂_X, RatFunc.algebraMap_X] at this
    show φ (Flat.ext (algebraMap M.K (RatFunc M.K)) RatFunc.X (D.R.length + r) g j) = _
    unfold Flat.ext
    split_ifs with h3 h4
    · rw [h1, H.atom, atomVal, atomVal]; split_ifs <;> first | rfl | omega
    · rw [h2, atomVal, ite_eq_right (by omega), ite_eq_left (by omega), h4, Nat.add_sub_cancel_left]
    · rw [map_zero, atomVal, ite_eq_right (by omega), ite_eq_right (by omega)]

variable (M0 : Model P) (h0 : ∀ a, M0.ev a ∈ Alg) (w : ℕ → ℂ) {D : Base β} (hD : D.Ok M0.R.M) {fac : GPoly β → List (GPoly β)}
include hD

/-- **The procedures for the fractions are right**, on the same field. -/
theorem exists_flat (hf : FacCl M0.R.M fac) (h1 : ∀ a, M0.R.ldrOk a) : ∀ (r : ℕ) (h : ∀ j < r, Transcendental (Ef w j) (w j)),
    ∃ (R' : RischField (towerModel M0 h0 w r h).1.K (flatOps D P r)) (g : ℕ → (towerModel M0 h0 w r h).1.K), FlatOk D M0 w fac (towerModel M0 h0 w r h).1 R' g
  | 0, h => by
    show ∃ (R' : RischField M0.K (flatOps D P 0)) (g : ℕ → M0.K), FlatOk (r := 0) D M0 w fac M0 R' g
    let M' : CField (Fl D.R D.R.length) M0.K (Flat.ops D.R D.R.length) := Fl.model hD.vals M0.hK
    have h2 : ∀ a, M0.R.M.sem (D.out P.O a.1) = M'.sem a := fun a ↦ hD.sem_out M0 a
    have h3 : ∀ c, M'.sem (.ofPoly (D.inn c)) = M0.R.M.sem c := fun c ↦ (ev_pack hD.vals _).trans ((ev_one_right rfl).trans (hD.sem c))
    refine ⟨M0.R.recode M' h2 h3, D.val M0.R.M, hD.vals, fun _ ↦ rfl, h1, FacCl.recode hf h2 h3, h3, fun j ↦ ?_⟩
    rw [atomVal]
    split_ifs with h4 h5
    · rfl
    · exact absurd h5 h4
    · rw [hD.vals.zero j (not_lt.1 h4)]; exact map_zero _
  | r + 1, h => by
    obtain ⟨R', g, H⟩ := exists_flat hf h1 r fun j hj ↦ h j (by omega)
    exact H.step (eval₂_ne_zero _ (Ef w r) (towerModel M0 h0 w r fun j hj ↦ h j (by omega)).2 (h r r.lt_succ_self))

end

section

variable {T : Tower β} {ω : ℕ → ℂ} {M0 : Model T.P} (hs : T.Sound ω M0) (hS : RTB.Schanuel.Statement) {fac : GPoly β → List (GPoly β)}
  (hf : FacCl M0.R.M fac) (h1 : ∀ a, M0.R.ldrOk a) {D : Base β} (hD : D.Ok M0.R.M)

/-- **The field of the tower with fractions in all atoms.** -/
noncomputable def Tower.flat : ConstLevel :=
  let L := Tower.level hs hS hf h1
  have h := exists_flat M0 hs.alg (T.wv ω M0) hD hf h1 T.r (hs.trans hS)
  { α := Fl D.R (D.R.length + T.r)
    K := L.K
    diff := L.diff
    char := L.char
    P := flatOps D T.P T.r
    R := h.choose
    const := L.const
    ok := h.choose_spec.choose_spec.ok
    fac := flatFac D T.P fac T.r
    fac_spec := h.choose_spec.choose_spec.fac }

lemma Tower.flat_of (c : PT β T.r) : (Tower.flat hs hS hf h1 hD).R.M.sem (flatOf D T.r c) = (Tower.level hs hS hf h1).R.M.sem c :=
  (exists_flat M0 hs.alg (T.wv ω M0) hD hf h1 T.r (hs.trans hS)).choose_spec.choose_spec.of_sem c

/-- The values of the fractions, from those of the atoms. -/
lemma Tower.flat_sem : ∃ g : ℕ → (Tower.level hs hS hf h1).K, Vals D.R (D.R.length + T.r) g ∧
    (∀ a : Fl D.R (D.R.length + T.r), (Tower.flat hs hS hf h1 hD).R.M.sem a = Flat.ev g a.1) ∧
    ∀ j, Tower.levelEv hs hS hf h1 (g j) = atomVal D M0 (T.wv ω M0) T.r j := by
  obtain ⟨g, H⟩ := (exists_flat M0 hs.alg (T.wv ω M0) hD hf h1 T.r (hs.trans hS)).choose_spec
  exact ⟨g, H.vals, H.sem, H.atom⟩

/-- The complex value of a fraction. -/
lemma Tower.flat_ev (a : Fl D.R (D.R.length + T.r)) :
    Tower.levelEv hs hS hf h1 ((Tower.flat hs hS hf h1 hD).R.M.sem a) = Flat.ev (atomVal D M0 (T.wv ω M0) T.r) a.1 := by
  obtain ⟨g, -, h2, h3⟩ := Tower.flat_sem hs hS hf h1 hD
  refine (congrArg _ (h2 a)).trans ?_
  rw [Flat.ev, Flat.ev, ← funext h3]
  exact (map_div₀ _ _ _).trans (congrArg₂ (· / ·) (Flat.eval_map _ g _).symm (Flat.eval_map _ g _).symm)

/-- **The field of the tower with fractions that are worked out when they are needed.** -/
noncomputable def Tower.lazy : ConstLevel :=
  let L := Tower.level hs hS hf h1
  have h := (exists_flat M0 hs.alg (T.wv ω M0) hD hf h1 T.r (hs.trans hS)).choose_spec.choose_spec
  let M' : CField (Lz D.R (D.R.length + T.r)) L.K (Lz.lzOps _ _) := Lz.model h.vals L.const
  { α := Lz D.R (D.R.length + T.r)
    K := L.K
    diff := L.diff
    char := L.char
    P := (flatOps D T.P T.r).recode (Lz.lzOps _ _) Lz.get .of
    R := (exists_flat M0 hs.alg (T.wv ω M0) hD hf h1 T.r (hs.trans hS)).choose.recode M' (fun a ↦ h.sem a.get) fun b ↦ (h.sem b).symm
    const := L.const
    ok := h.ok
    fac := fun p ↦ (flatFac D T.P fac T.r (p.map Lz.get)).map (·.map .of)
    fac_spec := FacCl.recode h.fac (fun a ↦ h.sem a.get) fun b ↦ (h.sem b).symm }

lemma Tower.lazy_sem (a : Lz D.R (D.R.length + T.r)) : (Tower.lazy hs hS hf h1 hD).R.M.sem a = (Tower.flat hs hS hf h1 hD).R.M.sem a.get :=
  ((exists_flat M0 hs.alg (T.wv ω M0) hD hf h1 T.r (hs.trans hS)).choose_spec.choose_spec.sem a.get).symm

end

/-- The roots as expressions, in the order of the atoms. -/
lemma rcBase_exs : ∀ (rs : List RStep) (h : rcOk rs = true),
    List.Forall₂ (fun g e ↦ (rcModel rs h).M.val g = e.val) (rcBase rs).gens (genExs rs).reverse
  | [], _ => .nil
  | r :: rs, h => by
    have hrs := (rcOk_cons h).1
    have hv := fun c ↦ RCModel.step_val r (rcModel_ball rs hrs) (rcModel_gens rs hrs) h c
    rw [genExs, List.reverse_cons]
    refine List.rel_append (R := fun g e ↦ (rcModel (r :: rs) h).M.val g = e.val) (List.forall₂_map_left_iff.2 ((rcBase_exs rs hrs).imp fun g e hg ↦ ?_)) (.cons ?_ .nil)
    · refine (hv [g]).trans (Eq.trans ?_ hg)
      simp [Model.val]
    · refine (hv [(rcOps rs).O.zero, (rcOps rs).O.one]).trans ?_
      rw [rootEx_val (genExs_val rs)]
      simp [CField.sem_zero, CField.sem_one]

end VerifiedRisch.CTower
