import VerifiedRisch.ConstBase
import VerifiedRisch.ConstTowerZero
import VerifiedRisch.FactorRatFast

/-!
# Fields of constants with several roots of rationals

`ℚ(θ₁, …, θ_k)` with `θⱼ = exp (log aⱼ / nⱼ)`, built one root at a time as `K[y]/(yⁿ − a)` over the field
before it (`rootOps`, `rootField`), so that each `θⱼ` is sent to its principal value. That `yⁿ − a` is
irreducible over the field before it is checked with that field's factors (`rcOk`), which are proved
complete (`FacCl`).
-/

open Polynomial Differential

namespace VerifiedRisch.CTower

/-- Codes of a field with `k` roots. -/
def RC : ℕ → Type
  | 0 => ℚ
  | k + 1 => GPoly (RC k)

/-- `yⁿ − b`. -/
def binomC {α : Type} (O : COps α) (b : α) (n : ℕ) : GPoly α :=
  O.neg b :: GPoly.monomial O (n - 1) O.one

/-- `0` and `1` in the field with `k` roots, written without its operations. -/
def rcZero : (k : ℕ) → RC k
  | 0 => (0 : ℚ)
  | _ + 1 => ([] : GPoly _)

def rcOne : (k : ℕ) → RC k
  | 0 => (1 : ℚ)
  | k + 1 => ([rcOne k] : GPoly _)

/-- The codes of the roots `θⱼ` of the field with the roots `rs`, the last first. -/
def rcGens : (rs : List RStep) → List (RC rs.length)
  | [] => []
  | _ :: rs => ([rcZero rs.length, rcOne rs.length] : GPoly (RC rs.length)) ::
      (rcGens rs).map fun g ↦ ([g] : GPoly (RC rs.length))

/-- `∏ gⱼ^kⱼ`. -/
def monoC {α : Type} (O : COps α) (gs : List α) (e : List ℕ) : α :=
  (List.zipWith (fun (g : α) (k : ℕ) ↦ CodeEval.zpowC O g (k : ℤ)) gs e).foldr O.mul O.one

/-- `Σ q ∏ gⱼ^kⱼ`. -/
def radC {α : Type} (O : COps α) (gs : List α) (rad : List (ℚ × List ℕ)) : α :=
  rad.foldr (fun t acc ↦ O.add (O.mul (ratCode O t.1) (monoC O gs t.2)) acc) O.zero

/-- The same with numbers. -/
noncomputable def monoV (vs : List ℂ) (e : List ℕ) : ℂ := (List.zipWith (fun v k ↦ v ^ k) vs e).foldr (· * ·) 1

noncomputable def radV (vs : List ℂ) (rad : List (ℚ × List ℕ)) : ℂ :=
  rad.foldr (fun t acc ↦ (t.1 : ℂ) * monoV vs t.2 + acc) 0

/-- The same with balls. -/
def monoB (bs : List CSeq) (e : List ℕ) : CSeq :=
  (List.zipWith (fun b k ↦ Tower.powN b k) bs e).foldr (fun x y ↦ (x.mul y).round) (CSeq.const (1, 0))

def radB (bs : List CSeq) (rad : List (ℚ × List ℕ)) : CSeq :=
  rad.foldr (fun t acc ↦ (((CSeq.const (t.1, 0)).mul (monoB bs t.2)).round.add acc).round) (CSeq.const 0)

/-- Some ball shows the real part of the number in `(2⁻²⁰, 2²⁰)` and its imaginary part below `2²⁰` in size:
the numbers whose logarithm `logQ` looks for (unproved that the search ends quickly on them; refusing the
others keeps it from tiny and huge numbers and from the branch cut). -/
def logSafe (b : CSeq) : Bool :=
  [8, 16, 32, 64].any fun k ↦ (b k).any fun c ↦
    decide (1 / 2 ^ 20 + c.2 < c.1.1 ∧ c.1.1 + c.2 < 2 ^ 20 ∧ |c.1.2| + c.2 < 2 ^ 20)

/-- A Gaussian rational near the principal logarithm of the number of `b`, found by the certified search, for
numbers that pass `logSafe`. -/
def logQ (b : CSeq) : Option QI :=
  if logSafe b then ([0, 1, 2, 3].flatMap (ExpLog.logGuess b)).findSome? (ExpLog.logTestQ b) else none

/-- `exp (log b / n)`, principal, the radicand given by balls. -/
def rootB (b : CSeq) (n : ℕ) : CSeq :=
  match logQ b with
  | some q => ((b.logNear q).mul (CSeq.const ((1 / n : ℚ), 0))).round.exp
  | none => fun _ ↦ none

/-- `rootB`, given the result of `logQ`: a closure made with it searches only once, not at each precision. -/
def rootBq (b : CSeq) (n : ℕ) : Option QI → CSeq
  | some q => ((b.logNear q).mul (CSeq.const ((1 / n : ℚ), 0))).round.exp
  | none => fun _ ↦ none

lemma rootBq_logQ (b : CSeq) (n : ℕ) : rootBq b n (logQ b) = rootB b n := by
  unfold rootB; cases logQ b <;> rfl

/-- The values of the roots, the last first. -/
noncomputable def rvals : List RStep → List ℂ
  | [] => []
  | r :: rs => Complex.exp (Complex.log (radV (rvals rs) r.rad) / r.n) :: rvals rs

/-- `exp (log b / n)` for the root `r` over the roots `rs`. -/
noncomputable def rootVal (rs : List RStep) (r : RStep) : ℂ :=
  Complex.exp (Complex.log (radV (rvals rs) r.rad) / r.n)

/-- Balls for the roots, the last first. -/
def rballs : List RStep → List CSeq
  | [] => []
  | r :: rs =>
    let l := rballs rs
    -- `rootBq` with `logQ` computed here: the closure searches for the logarithm once, not at each precision
    (match r.ratQ? with
      | some a => Tower.rootNum a r.n
      | none => let b := radB l r.rad; rootBq b r.n (logQ b)) :: l

/-- The ball of the root `r` over the roots `rs`. -/
def rootBall (rs : List RStep) (r : RStep) : CSeq :=
  match r.ratQ? with
  | some a => Tower.rootNum a r.n
  | none => let b := radB (rballs rs) r.rad; rootBq b r.n (logQ b)

/-- Balls for the elements of the field with the roots `rs`, each root at its principal value. -/
def ballRC : (rs : List RStep) → RC rs.length → CSeq
  | [], q => CSeq.const (q, 0)
  | r :: rs, c => CSeq.horner (ballRC rs) (rootBall rs r) (show GPoly (RC rs.length) from c)

/-- `q` is not `0` at the principal root `r`, shown by balls. -/
def rcSep (r : RStep) (rs : List RStep) (q : GPoly (RC rs.length)) : Bool :=
  [24, 64, 160].any fun k ↦ (CSeq.horner (ballRC rs) (rootBall rs r) q).sep k

/-- The radicand, in the field before. -/
def radCodeD (rs : List RStep) (D : RischOps (RC rs.length) × (GPoly (RC rs.length) → List (GPoly (RC rs.length))))
    (r : RStep) : RC rs.length :=
  radC D.1.O (rcGens rs) r.rad

/-- The factor of `yⁿ − b` that the principal root is a root of: the one factor of the field before
(with the operations and factors `D`) at which the other factors are shown not `0` by balls. -/
def rcPickF (rs : List RStep) (D : RischOps (RC rs.length) × (GPoly (RC rs.length) → List (GPoly (RC rs.length))))
    (r : RStep) : GPoly (RC rs.length) :=
  let l := D.2 (binomC D.1.O (radCodeD rs D r) r.n)
  match (List.range l.length).find? (fun j ↦ (l.eraseIdx j).all (rcSep r rs)) with
  | some j => l.getD j []
  | none => binomC D.1.O (radCodeD rs D r) r.n

/-- The operations and factors of the field with the roots `rs` (the last root first). -/
def rcData : (rs : List RStep) → RischOps (RC rs.length) × (GPoly (RC rs.length) → List (GPoly (RC rs.length)))
  | [] => (ratOps, facRatZ)
  | r :: rs =>
    let F := rcPickF rs (rcData rs) r
    (rootOps (rcData rs).1 (rcData rs).2 F, facAlg (rcData rs).1.O (rcData rs).2 F)

/-- The operations of the field with the roots `rs`. -/
abbrev rcOps (rs : List RStep) : RischOps (RC rs.length) := (rcData rs).1

/-- The radicand of `r` in the field with the roots `rs`. -/
abbrev radCode (r : RStep) (rs : List RStep) : RC rs.length := radCodeD rs (rcData rs) r

/-- The factors of `yⁿ − b` over the field with the roots `rs`. -/
abbrev rcCand (r : RStep) (rs : List RStep) : List (GPoly (RC rs.length)) :=
  (rcData rs).2 (binomC (rcOps rs).O (radCode r rs) r.n)

/-- The place of the factor that the principal root is a root of. -/
def rcPick (r : RStep) (rs : List RStep) : Option ℕ :=
  (List.range (rcCand r rs).length).find? fun j ↦ ((rcCand r rs).eraseIdx j).all (rcSep r rs)

/-- The factor of `yⁿ − b` over the field with the roots `rs` that the principal root is a root of. -/
abbrev rcF (r : RStep) (rs : List RStep) : GPoly (RC rs.length) := rcPickF rs (rcData rs) r

/-- The degree that the root `r` adds. -/
def rcDeg (r : RStep) (rs : List RStep) : ℕ := degOf (rcOps rs).O (rcF r rs)

/-- The degree over `ℚ` of the field with the roots `rs` (used only to bound the work). -/
def rcDegQ : List RStep → ℕ
  | [] => 1
  | r :: rs => rcDeg r rs * rcDegQ rs

/-- The radicand is a nonzero rational, or its balls give a logarithm and show a positive real part. -/
def radOk (r : RStep) (rs : List RStep) : Bool :=
  match r.ratQ? with
  | some a => decide (a ≠ 0)
  | none => (logQ (radB (rballs rs) r.rad)).isSome &&
      [8, 16, 32, 64].any fun k ↦ ((radB (rballs rs) r.rad) k).any fun b ↦ b.2 < b.1.1

/-- **The check**: each root `exp (log b / n)` has `n > 0`, its radicand passes `radOk`, a size bound holds,
and one factor of `yⁿ − b` over the field before it has the others shown not `0` at the root. -/
def rcOk : List RStep → Bool
  | [] => true
  | r :: rs => rcOk rs && decide (0 < r.n) && radOk r rs &&
      -- factoring costs much beyond `yⁿ − a` of degree `30` over `ℚ`, and beyond degree `12` over `ℚ`
      -- in all over a larger field (the norm that `facAlg` factors)
      decide (if rcDegQ rs = 1 then r.n ≤ 30 else r.n * rcDegQ rs ≤ 12) && (rcPick r rs).isSome

section Sem

variable {α : Type} {O : COps α} {K : Type} [Field K] [Differential K] [CharZero K] (M : CField α K O)

omit [CharZero K] in
lemma toPoly_binomC (b : α) {n : ℕ} (hn : 0 < n) : GPoly.toPoly M (binomC O b n) = X ^ n - C (M.sem b) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [binomC, GPoly.toPoly_cons, M.sem_neg, GPoly.toPoly_monomial, M.sem_one, C_1, one_mul,
    Nat.succ_sub_one, map_neg, pow_succ']
  ring

omit [CharZero K] in
lemma polyEval_toPoly (ev : K →+* ℂ) (x : ℂ) : ∀ l : GPoly α,
    polyEval (fun a ↦ ev (M.sem a)) l x = (GPoly.toPoly M l).eval₂ ev x
  | [] => by simp [polyEval]
  | a :: l => by
    rw [polyEval, polyEval_toPoly ev x l, GPoly.toPoly_cons, eval₂_add, eval₂_C, eval₂_mul, eval₂_X]

end Sem

lemma rcOk_cons {r : RStep} {rs : List RStep} (h : rcOk (r :: rs) = true) :
    rcOk rs = true ∧ 0 < r.n ∧ radOk r rs = true ∧ ∃ j, rcPick r rs = some j := by
  simp only [rcOk, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.2⟩

lemma rcPick_spec {r : RStep} {rs : List RStep} {j : ℕ} (h : rcPick r rs = some j) :
    ∃ hj : j < (rcCand r rs).length, rcF r rs = (rcCand r rs)[j] ∧
      ∀ q ∈ (rcCand r rs).eraseIdx j, rcSep r rs q = true := by
  have hm := List.mem_range.1 (List.mem_of_find?_eq_some h)
  have hp := List.find?_some h
  simp only [List.all_eq_true] at hp
  refine ⟨hm, ?_, hp⟩
  simp only [rcF, rcPickF]
  rw [show (List.range (rcCand r rs).length).find? _ = some j from h]
  exact List.getD_eq_getElem _ _ hm

lemma rcF_mem {r : RStep} {rs : List RStep} (h : rcOk (r :: rs) = true) : rcF r rs ∈ rcCand r rs := by
  obtain ⟨-, -, -, j, hj⟩ := rcOk_cons h
  obtain ⟨hl, he, -⟩ := rcPick_spec hj
  rw [he]; exact List.getElem_mem hl

/-! ### Values and balls of the radicands -/

lemma radV_cons (vs : List ℂ) (t : ℚ × List ℕ) (rad : List (ℚ × List ℕ)) :
    radV vs (t :: rad) = (t.1 : ℂ) * monoV vs t.2 + radV vs rad := rfl

lemma monoB_to : ∀ {bs : List CSeq} {vs : List ℂ}, Tower.ListTo bs vs → ∀ e : List ℕ, (monoB bs e).To (monoV vs e)
  | [], [], _, e => by cases e <;> simpa [monoB, monoV] using CSeq.to_const (1, 0) |>.cast (by simp)
  | b :: bs, v :: vs, h, [] => by simpa [monoB, monoV] using (CSeq.to_const (1, 0)).cast (by simp)
  | b :: bs, v :: vs, h, k :: e => by
    have ih := monoB_to h.2 e
    simp only [monoB, monoV, List.zipWith_cons_cons, List.foldr_cons] at ih ⊢
    exact ((Tower.powN_to h.1 k).mul ih).round
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim

lemma radB_to {bs : List CSeq} {vs : List ℂ} (h : Tower.ListTo bs vs) :
    ∀ rad : List (ℚ × List ℕ), (radB bs rad).To (radV vs rad)
  | [] => (CSeq.to_const 0).cast (by simp [radV])
  | t :: rad => by
    have := ((((CSeq.to_const (t.1, 0)).mul (monoB_to h t.2)).round.add (radB_to h rad)).round)
    exact this.cast (by rw [radV_cons, QI.toC_rat])

lemma logQ_spec {b : CSeq} {u : ℂ} (hb : b.To u) {q : QI} (h : logQ b = some q) :
    u ≠ 0 ∧ ‖Complex.log u - q.toC‖ ≤ 1 / 8 := by
  unfold logQ at h
  split_ifs at h
  obtain ⟨r, -, hr⟩ := List.exists_of_findSome?_eq_some h
  exact ExpLog.logTestQ_sound hb hr

lemma rootB_to {b : CSeq} {u : ℂ} (hb : b.To u) (n : ℕ) (h : (logQ b).isSome = true) :
    (rootB b n).To (Complex.exp (Complex.log u / n)) := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨h0, h1⟩ := logQ_spec hb hq
  unfold rootB
  rw [hq]
  refine ((((hb.logNear (Complex.exp_log h0) h1).mul (CSeq.to_const _)).round).exp).cast ?_
  rw [QI.toC_rat]; push_cast; ring_nf

lemma ratQ_rad {r : RStep} {a : ℚ} (h : r.ratQ? = some a) : r.rad = [(a, [])] := by
  unfold RStep.ratQ? at h
  split at h <;> simp_all

lemma radV_ofQ (vs : List ℂ) (a : ℚ) : radV vs [(a, [])] = a := by
  simp [radV, monoV]

lemma rootVal_ofQ {rs : List RStep} {r : RStep} {a : ℚ} (h : r.ratQ? = some a) :
    rootVal rs r = Complex.exp (Complex.log a / r.n) := by
  rw [rootVal, ratQ_rad h, radV_ofQ]

lemma rootBall_to {rs : List RStep} {r : RStep} (hb : Tower.ListTo (rballs rs) (rvals rs))
    (hr : radOk r rs = true) : (rootBall rs r).To (rootVal rs r) := by
  unfold rootBall
  cases ha : r.ratQ? with
  | some a => rw [rootVal_ofQ ha]; exact Tower.rootNum_to a r.n
  | none =>
    simp only [radOk, ha, Bool.and_eq_true] at hr
    simp only [rootBq_logQ]
    exact rootB_to (radB_to hb r.rad) r.n hr.1

theorem rballs_to : ∀ {rs : List RStep}, rcOk rs = true → Tower.ListTo (rballs rs) (rvals rs)
  | [], _ => trivial
  | r :: rs, h => by
    have ih := rballs_to (rcOk_cons h).1
    exact ⟨rootBall_to ih (rcOk_cons h).2.2.1, ih⟩

lemma radV_ne_zero {rs : List RStep} {r : RStep} (h : rcOk (r :: rs) = true) : radV (rvals rs) r.rad ≠ 0 := by
  have hr := (rcOk_cons h).2.2.1
  cases ha : r.ratQ? with
  | some a =>
    simp only [radOk, ha, decide_eq_true_eq] at hr
    rw [ratQ_rad ha, radV_ofQ]; exact_mod_cast hr
  | none =>
    simp only [radOk, ha, Bool.and_eq_true] at hr
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hr.1
    exact (logQ_spec (radB_to (rballs_to (rcOk_cons h).1) r.rad) hq).1

lemma rootVal_pow {rs : List RStep} {r : RStep} (h : rcOk (r :: rs) = true) :
    rootVal rs r ^ r.n = radV (rvals rs) r.rad := by
  rw [rootVal, ← Complex.exp_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast (rcOk_cons h).2.1.ne'),
    Complex.exp_log (radV_ne_zero h)]

/-- **A model of the field with the roots `rs`**, its factors proved complete. -/
structure RCModel (rs : List RStep) where
  M : Model (rcOps rs)
  hfac : FacCl M.R.M (rcData rs).2

/-- The roots' codes have the roots' values. -/
def RCModel.GensOk {rs : List RStep} (Mp : RCModel rs) : Prop :=
  List.Forall₂ (fun g v ↦ Mp.M.val g = v) (rcGens rs) (rvals rs)

section Gens

variable {β : Type} {P : RischOps β} (M : Model P)

lemma val_monoC : ∀ {gs : List β} {vs : List ℂ}, List.Forall₂ (fun g v ↦ M.val g = v) gs vs → ∀ e : List ℕ,
    M.val (monoC P.O gs e) = monoV vs e
  | [], [], _, e => by cases e <;> simp [monoC, monoV]
  | g :: gs, v :: vs, _, [] => by simp [monoC, monoV]
  | g :: gs, v :: vs, .cons hg h, k :: e => by
    have ih := val_monoC h e
    simp only [monoC, monoV, List.zipWith_cons_cons, List.foldr_cons, Model.val_mul, Model.val_zpowC, hg] at ih ⊢
    rw [ih, zpow_natCast]

lemma val_radC {gs : List β} {vs : List ℂ} (h : List.Forall₂ (fun g v ↦ M.val g = v) gs vs) :
    ∀ rad : List (ℚ × List ℕ), M.val (radC P.O gs rad) = radV vs rad
  | [] => by simp [radC, radV]
  | t :: rad => by
    have ih := val_radC h rad
    simp only [radC, List.foldr_cons] at ih ⊢
    rw [Model.val_add, Model.val_mul, Model.val_ratCode, val_monoC M h, radV_cons, ← ih]

end Gens

section Step

variable {rs : List RStep} (Mp : RCModel rs) (r : RStep)

lemma rcF_irr (h : rcOk (r :: rs) = true) : Irreducible (GPoly.toPoly Mp.M.R.M (rcF r rs)) :=
  Mp.hfac.irr _ _ (rcF_mem h)

lemma rcF_monic (h : rcOk (r :: rs) = true) : (GPoly.toPoly Mp.M.R.M (rcF r rs)).Monic :=
  Mp.hfac.monic _ _ (rcF_mem h)

variable {Mp} in
/-- A polynomial over the field before, at the principal root, as balls. -/
lemma horner_rcTo (hb : ∀ c, (ballRC rs c).To (Mp.M.val c)) (hr : radOk r rs = true)
    (hl : Tower.ListTo (rballs rs) (rvals rs)) (q : GPoly (RC rs.length)) :
    (CSeq.horner (ballRC rs) (rootBall rs r) q).To
      ((GPoly.toPoly Mp.M.R.M q).eval₂ Mp.M.ev (rootVal rs r)) := by
  rw [← polyEval_toPoly]
  exact CSeq.horner_to (rootBall_to hl hr) q fun a _ ↦ hb a

variable {Mp} in
/-- **The principal root is a root of the factor picked**: some monic irreducible factor of `yⁿ − b`
over the field before has it as a root (its minimal polynomial), the factors are complete, and the
others are not `0` there. -/
lemma eval₂_rcF (hb : ∀ c, (ballRC rs c).To (Mp.M.val c)) (hg : Mp.GensOk) (h : rcOk (r :: rs) = true) :
    (GPoly.toPoly Mp.M.R.M (rcF r rs)).eval₂ Mp.M.ev (rootVal rs r) = 0 := by
  obtain ⟨hrs, hn, hra, j, hj⟩ := rcOk_cons h
  obtain ⟨hl, he, hsep⟩ := rcPick_spec hj
  let _ : Algebra Mp.M.K ℂ := Mp.M.ev.toAlgebra
  have hp : GPoly.toPoly Mp.M.R.M (binomC (rcOps rs).O (radCode r rs) r.n) =
      X ^ r.n - C (Mp.M.R.M.sem (radCode r rs)) := toPoly_binomC _ _ hn
  have hv : Mp.M.ev (Mp.M.R.M.sem (radCode r rs)) = radV (rvals rs) r.rad := val_radC Mp.M hg r.rad
  have hroot : aeval (rootVal rs r) (X ^ r.n - C (Mp.M.R.M.sem (radCode r rs))) = 0 := by
    simp [aeval_def, RingHom.algebraMap_toAlgebra, rootVal_pow h, hv]
  have hint : IsIntegral Mp.M.K (rootVal rs r) :=
    ⟨_, monic_X_pow_sub_C _ hn.ne', by rw [← aeval_def]; exact hroot⟩
  obtain ⟨q, hq, hqg⟩ := Mp.hfac.complete (binomC (rcOps rs).O (radCode r rs) r.n)
    (by rw [hp]; exact X_pow_sub_C_ne_zero hn _) _ (minpoly.monic hint) (minpoly.irreducible hint)
    (by rw [hp]; exact minpoly.dvd _ _ hroot)
  have hz : (GPoly.toPoly Mp.M.R.M q).eval₂ Mp.M.ev (rootVal rs r) = 0 := by
    rw [hqg, ← RingHom.algebraMap_toAlgebra Mp.M.ev, ← aeval_def]
    exact minpoly.aeval _ _
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
  by_cases hij : i = j
  · subst hij; rw [he]; exact hz
  · have hks : (rcCand r rs)[i] ∈ (rcCand r rs).eraseIdx j :=
      List.mem_eraseIdx_iff_getElem.2 ⟨i, hi, hij, rfl⟩
    have hs := hsep _ hks
    simp only [rcSep, List.any_eq_true] at hs
    obtain ⟨p, -, hsp⟩ := hs
    exact absurd hz ((horner_rcTo r hb hra (rballs_to hrs) _).ne_of_sep hsp)

variable {Mp} in
/-- **One more root**: `K[y]/(F)`, `F` the factor of `yⁿ − b` picked, `y` sent to `exp (log b / n)`. -/
noncomputable def RCModel.step (hb : ∀ c, (ballRC rs c).To (Mp.M.val c)) (hg : Mp.GensOk)
    (h : rcOk (r :: rs) = true) : RCModel (r :: rs) :=
  haveI := Fact.mk (rcF_irr Mp r h)
  haveI := Fact.mk (rcF_monic Mp r h)
  { M := { K := AL Mp.M.R.M (rcF r rs)
           R := rootField (rcF r rs) Mp.M.R Mp.M.hK Mp.hfac
           hK := alg_deriv_zero Mp.M.R.M (rcF r rs) Mp.M.hK
           ev := AdjoinRoot.lift Mp.M.ev (rootVal rs r) (eval₂_rcF r hb hg h) }
    hfac := facAlg_spec Mp.M.R.M Mp.hfac (rcF r rs) }

variable {Mp} in
/-- The value of a code of the field with one more root: its polynomial at `exp (log b / n)`. -/
lemma RCModel.step_val (hb : ∀ c, (ballRC rs c).To (Mp.M.val c)) (hg : Mp.GensOk) (h : rcOk (r :: rs) = true)
    (c : GPoly (RC rs.length)) :
    (Mp.step r hb hg h).M.val c = (GPoly.toPoly Mp.M.R.M c).eval₂ Mp.M.ev (rootVal rs r) := by
  have := Fact.mk (rcF_irr Mp r h)
  have := Fact.mk (rcF_monic Mp r h)
  show AdjoinRoot.lift Mp.M.ev (rootVal rs r) (eval₂_rcF r hb hg h) (AdjoinRoot.mk _ _) = _
  rw [AdjoinRoot.lift_mk]

end Step

lemma ballRC_zero : ∀ rs : List RStep, (ballRC rs (rcZero rs.length)).To 0
  | [] => (CSeq.to_const _).cast (by simp [rcZero, QI.toC_rat])
  | _ :: _ => by simpa [ballRC, rcZero, CSeq.horner] using CSeq.to_const 0

lemma ballRC_one : ∀ rs : List RStep, (ballRC rs (rcOne rs.length)).To 1
  | [] => (CSeq.to_const _).cast (by simp [rcOne, QI.toC_rat])
  | _ :: rs => by simpa [ballRC, rcOne, CSeq.horner] using ballRC_one rs

lemma RCModel.gens_step {rs : List RStep} {Mp : RCModel rs} {r : RStep} (hb : ∀ c, (ballRC rs c).To (Mp.M.val c))
    (hg : Mp.GensOk) (h : rcOk (r :: rs) = true) : (Mp.step r hb hg h).GensOk := by
  have h0 := (hb _).unique (ballRC_zero rs)
  have h1 := (hb _).unique (ballRC_one rs)
  refine .cons ?_ ?_
  · rw [RCModel.step_val r hb hg h]
    simp only [GPoly.toPoly_cons, eval₂_add, eval₂_C, eval₂_mul, eval₂_X, GPoly.toPoly_nil, eval₂_zero, mul_zero,
      add_zero]
    rw [show Mp.M.ev (Mp.M.R.M.sem _) = Mp.M.val (rcZero rs.length) from rfl,
      show Mp.M.ev (Mp.M.R.M.sem _) = Mp.M.val (rcOne rs.length) from rfl, h0, h1, zero_add, mul_one]
    rfl
  · show List.Forall₂ (fun (g : GPoly (RC rs.length)) v ↦ (Mp.step r hb hg h).M.val g = v)
      ((rcGens rs).map fun g ↦ ([g] : GPoly (RC rs.length))) (rvals rs)
    have key : ∀ (gs : List (RC rs.length)) (vs : List ℂ), List.Forall₂ (fun g v ↦ Mp.M.val g = v) gs vs →
        List.Forall₂ (fun (g : GPoly (RC rs.length)) v ↦ (Mp.step r hb hg h).M.val g = v)
          (gs.map fun g ↦ ([g] : GPoly (RC rs.length))) vs := by
      intro gs vs hgs
      induction hgs with
      | nil => exact .nil
      | cons hgv _ ih =>
        refine .cons ?_ ih
        rw [RCModel.step_val r hb hg h]
        simp only [GPoly.toPoly_cons, eval₂_add, eval₂_C, eval₂_mul, eval₂_X, GPoly.toPoly_nil, mul_zero, add_zero]
        exact hgv
    exact key _ _ hg

/-- **The model of the field with the roots `rs`**, each root sent to its principal value, with the
balls of `ballRC` proved right and the roots' codes their values. -/
noncomputable def rcModelB : (rs : List RStep) → rcOk rs = true →
    {Mp : RCModel rs // (∀ c, (ballRC rs c).To (Mp.M.val c)) ∧ Mp.GensOk}
  | [], _ => ⟨⟨⟨ℚ, ratRischField, rat_deriv, algebraMap ℚ ℂ⟩, facRatZ_spec⟩, fun q ↦
      (CSeq.to_const (q, 0)).cast (by apply Complex.ext <;> (simp [QI.toC, Model.val]; try rfl)), .nil⟩
  | r :: rs, h =>
    let B := rcModelB rs (rcOk_cons h).1
    ⟨B.1.step r B.2.1 B.2.2 h, fun c ↦ by
      rw [RCModel.step_val r B.2.1 B.2.2 h c]
      exact horner_rcTo r B.2.1 (rcOk_cons h).2.2.1 (rballs_to (rcOk_cons h).1) c,
      RCModel.gens_step B.2.1 B.2.2 h⟩

/-- The model of the field with the roots `rs`. -/
noncomputable abbrev rcModel (rs : List RStep) (h : rcOk rs = true) : RCModel rs := (rcModelB rs h).1

lemma rcModel_ball (rs : List RStep) (h : rcOk rs = true) (c : RC rs.length) :
    (ballRC rs c).To ((rcModel rs h).M.val c) := (rcModelB rs h).2.1 c

lemma rcModel_gens (rs : List RStep) (h : rcOk rs = true) : (rcModel rs h).GensOk := (rcModelB rs h).2.2

/-! ### Coordinates over `ℚ` -/

/-- `v` padded with zeros to length `d`. -/
def padTo (d : ℕ) (v : List ℚ) : List ℚ := v ++ List.replicate (d - v.length) 0

/-! #### A table of the factors

The coordinates read the factors of the roots from a table made once (`rcDs`), since `rcF` computes them anew at
each call. -/

/-- A table of the operations and factors below each root, and of the factor picked for it. -/
def RCD : List RStep → Type
  | [] => Unit
  | r :: rs => ((RischOps (RC rs.length) × (GPoly (RC rs.length) → List (GPoly (RC rs.length)))) ×
      GPoly (RC rs.length)) × RCD rs

/-- The operations and factors of the field with the roots `rs`, read from the table. -/
def rcTop : (rs : List RStep) → RCD rs →
    RischOps (RC rs.length) × (GPoly (RC rs.length) → List (GPoly (RC rs.length)))
  | [], _ => (ratOps, facRatZ)
  | _ :: _, t => (rootOps t.1.1.1 t.1.1.2 t.1.2, facAlg t.1.1.1.O t.1.1.2 t.1.2)

/-- The table, each factor computed once. -/
def rcDs : (rs : List RStep) → RCD rs
  | [] => ()
  | r :: rs =>
    let d := rcDs rs
    let D := rcTop rs d
    ((D, rcPickF rs D r), d)

lemma rcTop_rcDs : ∀ rs : List RStep, rcTop rs (rcDs rs) = rcData rs
  | [] => rfl
  | r :: rs => by
    show (rootOps (rcTop rs (rcDs rs)).1 (rcTop rs (rcDs rs)).2 (rcPickF rs (rcTop rs (rcDs rs)) r),
      facAlg (rcTop rs (rcDs rs)).1.O (rcTop rs (rcDs rs)).2 (rcPickF rs (rcTop rs (rcDs rs)) r)) = rcData (r :: rs)
    rw [rcTop_rcDs rs]; rfl

/-- `rcDim`, from the table. -/
def rcDimW : (rs : List RStep) → RCD rs → ℕ
  | [], _ => 1
  | _ :: rs, t => degOf t.1.1.1.O t.1.2 * rcDimW rs t.2

/-- `rcOf`, from the table. -/
def rcOfW : (rs : List RStep) → RCD rs → List ℚ → RC rs.length
  | [], _, v => v.getD 0 0
  | _ :: rs, t, v => (List.range (degOf t.1.1.1.O t.1.2)).map fun i ↦
      rcOfW rs t.2 ((v.drop (i * rcDimW rs t.2)).take (rcDimW rs t.2))

/-- The rational coordinates of an element, from the table (unproved; used through `rcOf`). -/
def rcCoordsW : (rs : List RStep) → RCD rs → RC rs.length → List ℚ
  | [], _, a => [a]
  | _ :: rs, t, c =>
    let c' := GPoly.algRed t.1.1.1.O t.1.2 c
    (List.range (degOf t.1.1.1.O t.1.2)).flatMap fun i ↦
      padTo (rcDimW rs t.2) (rcCoordsW rs t.2 (c'.getD i t.1.1.1.O.zero))

lemma rcDs_cons (r : RStep) (rs : List RStep) : (rcDs (r :: rs)).1 = (rcData rs, rcF r rs) ∧
    (rcDs (r :: rs)).2 = rcDs rs := by
  refine ⟨?_, rfl⟩
  show (rcTop rs (rcDs rs), rcPickF rs (rcTop rs (rcDs rs)) r) = _
  rw [rcTop_rcDs]

/-- The degree of the field with the roots `rs` over `ℚ`. -/
def rcDim (rs : List RStep) : ℕ := rcDimW rs (rcDs rs)

/-- The element with the given rational coordinates. -/
def rcOf (rs : List RStep) : List ℚ → RC rs.length := rcOfW rs (rcDs rs)

lemma rcDim_nil : rcDim [] = 1 := rfl

lemma rcDim_cons (r : RStep) (rs : List RStep) : rcDim (r :: rs) = rcDeg r rs * rcDim rs := by
  rw [rcDim, rcDimW, (rcDs_cons r rs).1, (rcDs_cons r rs).2]; rfl

lemma rcOf_nil (v : List ℚ) : rcOf [] v = v.getD 0 0 := rfl

lemma rcOf_cons (r : RStep) (rs : List RStep) (v : List ℚ) :
    rcOf (r :: rs) v = (List.range (rcDeg r rs)).map fun i ↦ rcOf rs ((v.drop (i * rcDim rs)).take (rcDim rs)) := by
  rw [rcOf, rcOfW, (rcDs_cons r rs).1, (rcDs_cons r rs).2]; rfl

/-- The values of the basis `∏ θⱼ^iⱼ`. -/
noncomputable def rcω : (rs : List RStep) → ℕ → ℂ
  | [], i => if i = 0 then 1 else 0
  | r :: rs, k => rcω rs (k % rcDim rs) * rootVal rs r ^ (k / rcDim rs)

/-- The roots, with their codes. -/
def rcRoots : (rs : List RStep) → List (ℚ × ℕ × RC rs.length)
  | [] => []
  | r :: rs => ((match r.ratQ? with
      | some a => [(a, r.n, ([(rcOps rs).O.zero, (rcOps rs).O.one] : GPoly (RC rs.length)))]
      | none => []) ++
      (rcRoots rs).map fun t ↦ (t.1, t.2.1, ([t.2.2] : GPoly (RC rs.length))) : List (ℚ × ℕ × GPoly (RC rs.length)))

/-- The degree added is the degree of the factor. -/
lemma rcDeg_eq {r : RStep} {rs : List RStep} (Mp : RCModel rs) (h : rcOk (r :: rs) = true) :
    (GPoly.toPoly Mp.M.R.M (rcF r rs)).natDegree = rcDeg r rs :=
  natDegree_eq_degOf _ _ (rcF_irr Mp r h).ne_zero

lemma rcDeg_pos {r : RStep} {rs : List RStep} (Mp : RCModel rs) (h : rcOk (r :: rs) = true) :
    0 < rcDeg r rs := by
  rw [← rcDeg_eq Mp h]; exact (rcF_irr Mp r h).natDegree_pos

lemma rcDim_pos : ∀ {rs : List RStep}, rcOk rs = true → 0 < rcDim rs
  | [], _ => Nat.one_pos
  | _ :: rs, h => by
    rw [rcDim_cons]; exact Nat.mul_pos (rcDeg_pos (rcModel rs (rcOk_cons h).1) h) (rcDim_pos (rcOk_cons h).1)

lemma eval₂_toPoly_sum {α : Type} {O : COps α} {K : Type} [Field K] [Differential K] (M : CField α K O)
    (ev : K →+* ℂ) (x : ℂ) : ∀ l : GPoly α,
    (GPoly.toPoly M l).eval₂ ev x = ∑ i ∈ Finset.range l.length, ev (M.sem (l.getD i O.zero)) * x ^ i
  | [] => by simp
  | a :: l => by
    rw [GPoly.toPoly_cons, eval₂_add, eval₂_C, eval₂_mul, eval₂_X, eval₂_toPoly_sum M ev x l,
      List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

lemma sum_range_mul' (f : ℕ → ℂ) (d : ℕ) : ∀ n : ℕ,
    ∑ k ∈ Finset.range (n * d), f k = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range d, f (i * d + j)
  | 0 => by simp
  | n + 1 => by
    rw [Nat.succ_mul, Finset.sum_range_add, sum_range_mul' f d n, Finset.sum_range_succ]

lemma getD_chunk (v : List ℚ) (i d j : ℕ) (hj : j < d) :
    ((v.drop (i * d)).take d).getD j 0 = v.getD (i * d + j) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj, if_true, List.getElem?_drop]

lemma length_chunk_le (v : List ℚ) (i d : ℕ) : ((v.drop (i * d)).take d).length ≤ d := by simp

/-- **The element with given coordinates has the value they say.** -/
theorem rcOf_val : ∀ (rs : List RStep) (h : rcOk rs = true) (v : List ℚ), v.length ≤ rcDim rs →
    (rcModel rs h).M.val (rcOf rs v) = ∑ i ∈ Finset.range (rcDim rs), (v.getD i 0 : ℂ) * rcω rs i
  | [], _, v, hv => by
    simp only [rcOf_nil, rcDim_nil, rcω, Finset.sum_range_one, if_true, mul_one]
    show ((v.getD 0 0 : ℚ) : ℂ) = _
    rfl
  | r :: rs, h, v, hv => by
    have ih := rcOf_val rs (rcOk_cons h).1
    have hd := rcDim_pos (rcOk_cons h).1
    rw [rcOf_cons]
    refine (RCModel.step_val r (rcModel_ball rs (rcOk_cons h).1) (rcModel_gens rs (rcOk_cons h).1) h
      ((List.range (rcDeg r rs)).map fun i ↦ rcOf rs ((v.drop (i * rcDim rs)).take (rcDim rs)))).trans ?_
    rw [eval₂_toPoly_sum, rcDim_cons, sum_range_mul']
    simp only [List.length_map, List.length_range]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [List.getD_eq_getElem _ _ (by simpa using Finset.mem_range.1 hi), List.getElem_map, List.getElem_range]
    have := ih ((v.drop (i * rcDim rs)).take (rcDim rs)) (length_chunk_le _ _ _)
    rw [Model.val] at this
    rw [this, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.1 hj
    have e1 : (i * rcDim rs + j) % rcDim rs = j := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj']
    have e2 : (i * rcDim rs + j) / rcDim rs = i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hj', zero_add]
    rw [getD_chunk _ _ _ _ hj', rcω, e1, e2]
    ring

/-! ### What a tower needs of its base -/

lemma monoV_mem : ∀ {vs : List ℂ}, (∀ v ∈ vs, v ∈ Alg) → ∀ e : List ℕ, monoV vs e ∈ Alg
  | [], _, e => by cases e <;> simp [monoV]
  | v :: vs, _, [] => by simp [monoV]
  | v :: vs, h, k :: e => by
    simp only [monoV, List.zipWith_cons_cons, List.foldr_cons] at *
    exact mul_mem (pow_mem (h v List.mem_cons_self) k)
      (monoV_mem (fun w hw ↦ h w (List.mem_cons_of_mem _ hw)) e)

lemma radV_mem {vs : List ℂ} (h : ∀ v ∈ vs, v ∈ Alg) : ∀ rad : List (ℚ × List ℕ), radV vs rad ∈ Alg
  | [] => zero_mem _
  | t :: rad => by
    rw [radV_cons]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ t.1) (monoV_mem h t.2)) (radV_mem h rad)

theorem rvals_alg : ∀ {rs : List RStep}, rcOk rs = true → ∀ v ∈ rvals rs, v ∈ Alg
  | [], _, v, hv => by simp [rvals] at hv
  | r :: rs, h, v, hv => by
    rcases List.mem_cons.1 hv with rfl | hv
    · refine mem_algebraicClosure_iff.2 (IsAlgebraic.of_pow (rcOk_cons h).2.1 ?_)
      rw [show Complex.exp _ = rootVal rs r from rfl, rootVal_pow h]
      exact mem_algebraicClosure_iff.1 (radV_mem (rvals_alg (rcOk_cons h).1) r.rad)
    · exact rvals_alg (rcOk_cons h).1 v hv

lemma rootVal_alg {r : RStep} {rs : List RStep} (h : rcOk (r :: rs) = true) : IsAlgebraic ℚ (rootVal rs r) :=
  mem_algebraicClosure_iff.1 (rvals_alg h _ List.mem_cons_self)

lemma rcModel_step_ev {r : RStep} {rs : List RStep} (h : rcOk (r :: rs) = true) (x : (rcModel (r :: rs) h).M.K) :
    ∃ p : (rcModel rs (rcOk_cons h).1).M.K[X],
      (rcModel (r :: rs) h).M.ev x = p.eval₂ (rcModel rs (rcOk_cons h).1).M.ev (rootVal rs r) := by
  have := Fact.mk (rcF_irr (rcModel rs (rcOk_cons h).1) r h)
  have := Fact.mk (rcF_monic (rcModel rs (rcOk_cons h).1) r h)
  induction x using AdjoinRoot.induction_on with
  | ih p => exact ⟨p, AdjoinRoot.lift_mk (eval₂_rcF r (rcModel_ball rs (rcOk_cons h).1) (rcModel_gens rs (rcOk_cons h).1) h) _⟩

/-- The values are algebraic. -/
theorem rcModel_alg : ∀ (rs : List RStep) (h : rcOk rs = true) (x : (rcModel rs h).M.K),
    (rcModel rs h).M.ev x ∈ Alg
  | [], _, x => by
    show (((show ℚ from x) : ℚ) : ℂ) ∈ Alg
    exact IntermediateField.algebraMap_mem _ (show ℚ from x)
  | r :: rs, h, x => by
    obtain ⟨p, hp⟩ := rcModel_step_ev h x
    rw [hp]
    exact eval₂_mem _ Alg (rcModel_alg rs (rcOk_cons h).1)
      (mem_algebraicClosure_iff.2 (rootVal_alg h)) p

theorem rcω_alg : ∀ (rs : List RStep), rcOk rs = true → ∀ k, IsAlgebraic ℚ (rcω rs k)
  | [], _, k => by
    unfold rcω; split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  | r :: rs, h, k => (rcω_alg rs (rcOk_cons h).1 _).mul
      ((rootVal_alg h).pow _)

lemma rootVal_im_of {x : ℂ} (hx : x.im = 0) (hp : 0 < x.re) (n : ℕ) :
    (Complex.exp (Complex.log x / n)).im = 0 := by
  have hx' : x = ((x.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hx])
  rw [hx', show Complex.log ((x.re : ℝ) : ℂ) / n = ((Real.log x.re / n : ℝ) : ℂ) by
    rw [Complex.ofReal_div, Complex.ofReal_log hp.le]; push_cast; rfl,
    ← Complex.ofReal_exp, Complex.ofReal_im]

lemma monoV_im : ∀ {vs : List ℂ}, (∀ v ∈ vs, v.im = 0) → ∀ e : List ℕ, (monoV vs e).im = 0
  | [], _, e => by cases e <;> simp [monoV]
  | v :: vs, _, [] => by simp [monoV]
  | v :: vs, h, k :: e => by
    simp only [monoV, List.zipWith_cons_cons, List.foldr_cons] at *
    have h1 : (v ^ k).im = 0 := by
      have : v = ((v.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h v List.mem_cons_self])
      rw [this, ← Complex.ofReal_pow, Complex.ofReal_im]
    have h2 := monoV_im (fun w hw ↦ h w (List.mem_cons_of_mem _ hw)) e
    simp only [monoV] at h2
    rw [Complex.mul_im, h1, h2]; ring

lemma radV_im {vs : List ℂ} (h : ∀ v ∈ vs, v.im = 0) : ∀ rad : List (ℚ × List ℕ), (radV vs rad).im = 0
  | [] => by simp [radV]
  | t :: rad => by
    rw [radV_cons, Complex.add_im, Complex.mul_im, monoV_im h, radV_im h rad]; simp

/-- The roots are real when the rational radicands are positive: the other radicands are real by
induction, and their balls show a positive real part. -/
theorem rvals_im : ∀ {rs : List RStep}, rcOk rs = true → (∀ r ∈ rs, ∀ a, r.ratQ? = some a → 0 < a) →
    ∀ v ∈ rvals rs, v.im = 0
  | [], _, _, v, hv => by simp [rvals] at hv
  | r :: rs, h, hp, v, hv => by
    have ih := rvals_im (rcOk_cons h).1 fun r' hr' ↦ hp r' (List.mem_cons_of_mem _ hr')
    rcases List.mem_cons.1 hv with rfl | hv
    · show (rootVal rs r).im = 0
      cases ha : r.ratQ? with
      | some a =>
        have := hp r List.mem_cons_self a ha
        rw [rootVal_ofQ ha]
        exact rootVal_im_of (by simp) (by simpa using this) _
      | none =>
        have hr := (rcOk_cons h).2.2.1
        simp only [radOk, ha, Bool.and_eq_true, List.any_eq_true] at hr
        obtain ⟨-, k, -, hk⟩ := hr
        obtain ⟨b, hb, hlt⟩ : ∃ b, radB (rballs rs) r.rad k = some b ∧ b.2 < b.1.1 := by
          cases hbk : radB (rballs rs) r.rad k with
          | none => rw [hbk] at hk; simp at hk
          | some b => rw [hbk] at hk; exact ⟨b, rfl, by simpa using hk⟩
        have hball := (radB_to (rballs_to (rcOk_cons h).1) r.rad).1 k b hb
        have hre : 0 < (radV (rvals rs) r.rad).re := by
          have h1 := (Complex.re_le_norm (QI.toC b.1 - radV (rvals rs) r.rad)).trans hball
          have h2 : (QI.toC b.1).re = b.1.1 := rfl
          simp only [Complex.sub_re, h2] at h1
          have : ((b.2 : ℚ) : ℝ) < ((b.1.1 : ℚ) : ℝ) := by exact_mod_cast hlt
          linarith
        exact rootVal_im_of (radV_im ih r.rad) hre _
    · exact ih v hv

lemma eval₂_im {K : Type} [Field K] (ev : K →+* ℂ) (hE : ∀ a, (ev a).im = 0) {v : ℂ} (hv : v.im = 0)
    (p : K[X]) : (p.eval₂ ev v).im = 0 := by
  induction p using Polynomial.induction_on with
  | C a => rw [eval₂_C]; exact hE a
  | add p q hp hq => rw [eval₂_add, Complex.add_im, hp, hq, add_zero]
  | monomial n a h => rw [pow_succ, ← mul_assoc, eval₂_mul_X, Complex.mul_im, h, hv]; ring

/-- The values are real when every root is that of a positive rational. -/
theorem rcModel_real : ∀ (rs : List RStep) (h : rcOk rs = true), (∀ r ∈ rs, ∀ a, r.ratQ? = some a → 0 < a) →
    ∀ x : (rcModel rs h).M.K, ((rcModel rs h).M.ev x).im = 0
  | [], _, _, x => by
    show (((show ℚ from x) : ℚ) : ℂ).im = 0
    exact Complex.ratCast_im (show ℚ from x)
  | r :: rs, h, hp, x => by
    obtain ⟨p, hp'⟩ := rcModel_step_ev h x
    rw [hp']
    exact eval₂_im _ (rcModel_real rs (rcOk_cons h).1 fun r' hr ↦ hp r' (List.mem_cons_of_mem _ hr))
      (rvals_im h hp _ List.mem_cons_self) p

lemma rcRoots_val : ∀ (rs : List RStep) (h : rcOk rs = true), ∀ t ∈ rcRoots rs,
    0 < t.2.1 ∧ (rcModel rs h).M.val t.2.2 = Complex.exp (Complex.log t.1 / t.2.1)
  | [], _, t, ht => by simp [rcRoots] at ht
  | r :: rs, h, t, ht => by
    have ht' : t ∈ ((match r.ratQ? with
        | some a => [(a, r.n, ([(rcOps rs).O.zero, (rcOps rs).O.one] : GPoly (RC rs.length)))]
        | none => []) ++
        (rcRoots rs).map fun t ↦ (t.1, t.2.1, ([t.2.2] : GPoly (RC rs.length))) :
          List (ℚ × ℕ × GPoly (RC rs.length))) := ht
    rcases List.mem_append.1 ht' with ht | ht
    · cases ha : r.ratQ? with
      | none => simp only [ha] at ht; exact absurd ht List.not_mem_nil
      | some a =>
        simp only [ha] at ht
        have ht2 : t = (a, r.n, ([(rcOps rs).O.zero, (rcOps rs).O.one] : GPoly (RC rs.length))) :=
          List.mem_singleton.1 ht
        subst ht2
        refine ⟨(rcOk_cons h).2.1, ?_⟩
        refine (RCModel.step_val r (rcModel_ball rs (rcOk_cons h).1) (rcModel_gens rs (rcOk_cons h).1) h _).trans ?_
        rw [← rootVal_ofQ (rs := rs) ha]
        simp
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
      obtain ⟨hn, hv⟩ := rcRoots_val rs (rcOk_cons h).1 u hu
      refine ⟨hn, (RCModel.step_val r (rcModel_ball rs (rcOk_cons h).1) (rcModel_gens rs (rcOk_cons h).1) h _).trans ?_⟩
      rw [← hv]; simp [Model.val]

lemma natDegree_toPoly_lt {α : Type} {O : COps α} {K : Type} [Field K] [Differential K] (M : CField α K O)
    (l : GPoly α) {n : ℕ} (hn : 0 < n) (hl : l.length ≤ n) : (GPoly.toPoly M l).natDegree < n := by
  have : (GPoly.toPoly M l).natDegree ≤ n - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    have hN' : n - 1 < N := by exact_mod_cast hN
    rw [coeff_toPoly_sem, List.getD_eq_default _ _ (by omega)]
    exact M.sem_zero
  omega

/-- Coordinates of `0` are `0`. -/
theorem rcOf_eq_zero : ∀ (rs : List RStep) (h : rcOk rs = true) (v : List ℚ), v.length ≤ rcDim rs →
    (rcModel rs h).M.R.M.sem (rcOf rs v) = 0 → ∀ k < rcDim rs, v.getD k 0 = 0
  | [], _, v, _, h0, k, hk => by
    have hk0 : k = 0 := by simp [rcDim_nil] at hk; omega
    subst hk0
    exact h0
  | r :: rs, h, v, hv, h0, k, hk => by
    have hd := rcDim_pos (rcOk_cons h).1
    set Mp := rcModel rs (rcOk_cons h).1
    have hn := rcDeg_pos Mp h
    have := Fact.mk (rcF_irr Mp r h)
    have := Fact.mk (rcF_monic Mp r h)
    set l : GPoly (RC rs.length) := (List.range (rcDeg r rs)).map fun i ↦ rcOf rs ((v.drop (i * rcDim rs)).take (rcDim rs))
    rw [rcOf_cons] at h0
    have h0' : AdjoinRoot.mk (GPoly.toPoly Mp.M.R.M (rcF r rs)) (GPoly.toPoly Mp.M.R.M l) = 0 := h0
    have hF : (GPoly.toPoly Mp.M.R.M (rcF r rs)).natDegree = rcDeg r rs := rcDeg_eq Mp h
    have hz := alg_min_poly Mp.M.R.M (rcF r rs) _ (by rw [hF]; exact natDegree_toPoly_lt _ l hn (by simp [l])) h0'
    have hi : k / rcDim rs < rcDeg r rs := by
      rw [Nat.div_lt_iff_lt_mul hd]; simpa [rcDim_cons, Nat.mul_comm] using hk
    have hc := congrArg (·.coeff (k / rcDim rs)) hz
    simp only [coeff_toPoly_sem, coeff_zero] at hc
    rw [List.getD_eq_getElem _ _ (by simpa [l] using hi)] at hc
    simp only [l, List.getElem_map, List.getElem_range] at hc
    have := rcOf_eq_zero rs (rcOk_cons h).1 _ (length_chunk_le _ _ _) hc (k % rcDim rs) (Nat.mod_lt _ hd)
    rw [getD_chunk _ _ _ _ (Nat.mod_lt _ hd), Nat.div_add_mod'] at this
    exact this

/-- **The basis `∏ θⱼ^iⱼ` is linearly independent over `ℚ`.** -/
theorem rcω_indep (rs : List RStep) (h : rcOk rs = true) :
    LinearIndependent ℚ fun i : Fin (rcDim rs) ↦ rcω rs i := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  set v := List.ofFn g
  have hval := rcOf_val rs h v (by simp [v])
  have hsum : ∑ k ∈ Finset.range (rcDim rs), (v.getD k 0 : ℂ) * rcω rs k = 0 := by
    rw [Finset.sum_range, ← hg]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [List.getD_eq_getElem _ _ (by simp [v]), List.getElem_ofFn, Rat.smul_def]
  rw [hsum, Model.val, map_eq_zero_iff _ (RingHom.injective _)] at hval
  have := rcOf_eq_zero rs h v (by simp [v]) hval i i.2
  rwa [List.getD_eq_getElem _ _ (by simp [v]), List.getElem_ofFn] at this

/-! ### The tower over a field with several roots -/

lemma rcRoots_mem : ∀ {rs : List RStep}, ∀ r ∈ rs, ∀ a, r.ratQ? = some a → ∃ t ∈ rcRoots rs, t.1 = a
  | [], _, h, _, _ => by simp at h
  | r' :: rs, r, hr, a, ha => by
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨(a, r.n, ([(rcOps rs).O.zero, (rcOps rs).O.one] : GPoly (RC rs.length))),
        by simp only [rcRoots, ha]; exact List.mem_append_left _ List.mem_cons_self, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := rcRoots_mem r hr a ha
      exact ⟨_, List.mem_append_right _ (List.mem_map_of_mem ht), rfl⟩

/-! ### Exponentials of rational multiples of `πi` as roots of `−1` -/

/-- The number, if the expression is one. -/
def numOf : CExpr → Option QI
  | .num q => some q
  | _ => none

lemma numOf_val {z : CExpr} {q : QI} (h : numOf z = some q) : z.val = q.toC := by
  cases z <;> simp [numOf] at h; subst h; rfl

/-- `c` with `z = c log (−1)`, read off products with numbers and negations. -/
def piCoef : CExpr → Option QI
  | .log (.num q) => if q = (-1, 0) then some (1, 0) else none
  | .mul a b => ((piCoef b).bind fun c ↦ (numOf a).map fun x ↦ QI.mul x c).orElse fun _ ↦
      (piCoef a).bind fun c ↦ (numOf b).map fun x ↦ QI.mul c x
  | .neg a => (piCoef a).map fun c ↦ -c
  | _ => none

theorem piCoef_val : ∀ {z : CExpr} {c : QI}, piCoef z = some c → z.val = c.toC * Complex.log (-1)
  | .log (.num q), c, h => by
    simp only [piCoef] at h
    split_ifs at h with hq
    subst hq; cases h
    simp [CExpr.val, QI.toC_rat]
  | .mul a b, c, h => by
    simp only [piCoef] at h
    cases hb : piCoef b with
    | some cb =>
      cases ha : numOf a with
      | some x =>
        rw [hb, ha] at h; simp only [Option.bind_some, Option.map_some, Option.orElse_some, Option.some.injEq] at h
        subst h
        rw [CExpr.val, numOf_val ha, piCoef_val hb, QI.toC_mul]; ring
      | none =>
        rw [hb, ha] at h; simp only [Option.bind_some, Option.map_none, Option.orElse_none] at h
        obtain ⟨ca, hca, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
        rw [CExpr.val, numOf_val hx, piCoef_val hca, QI.toC_mul]; ring
    | none =>
      rw [hb] at h; simp only [Option.bind_none, Option.orElse_none] at h
      obtain ⟨ca, hca, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [CExpr.val, numOf_val hx, piCoef_val hca, QI.toC_mul]; ring
  | .neg a, c, h => by
    simp only [piCoef] at h
    obtain ⟨ca, hca, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [CExpr.val, piCoef_val hca, QI.toC_neg]; ring
  | .num _, _, h | .add _ _, _, h | .inv _, _, h | .exp _, _, h => by simp [piCoef] at h
  | .log (.add _ _), _, h | .log (.neg _), _, h | .log (.mul _ _), _, h | .log (.inv _), _, h
  | .log (.exp _), _, h | .log (.log _), _, h => by simp [piCoef] at h

/-- A number, or the inverse of one. -/
def qiOf : CExpr → Option QI
  | .num q => some q
  | .inv (.num q) => some (QI.inv q)
  | _ => none

lemma qiOf_val : ∀ {z : CExpr} {q : QI}, qiOf z = some q → z.val = q.toC
  | .num q, _, h => by simp only [qiOf, Option.some.injEq] at h; subst h; rfl
  | .inv (.num q), _, h => by
    simp only [qiOf, Option.some.injEq] at h; subst h; rw [CExpr.val, CExpr.val, QI.toC_inv]
  | .add _ _, _, h | .neg _, _, h | .mul _ _, _, h | .exp _, _, h | .log _, _, h => by simp [qiOf] at h
  | .inv (.add _ _), _, h | .inv (.neg _), _, h | .inv (.mul _ _), _, h | .inv (.inv _), _, h | .inv (.exp _), _, h
  | .inv (.log _), _, h => by simp [qiOf] at h

/-- `Σ c log w` over the pairs `(w, c)`, `c` a Gaussian rational. -/
noncomputable def linValC (l : List (CExpr × QI)) : ℂ := (l.map fun t ↦ t.2.toC * Complex.log t.1.val).sum

/-- `c (r + Σ c log w)`. -/
def lsc (c : QI) (p : QI × List (CExpr × QI)) : QI × List (CExpr × QI) :=
  (QI.mul c p.1, p.2.map fun t ↦ (t.1, QI.mul c t.2))

/-- `log w` as `Σ c log u`: `log (exp (c log u)) = c log u` for `0 < c ≤ 1` (the imaginary part `c arg u` stays in
`(−π, π]`), and `log (exp (log u)) = log u`. -/
def logTerm : CExpr → List (CExpr × QI)
  | .exp (.mul (.log u) (.num c)) =>
    if c.2 = 0 ∧ 0 < c.1 ∧ c.1 ≤ 1 then [(u, c)] else [(.exp (.mul (.log u) (.num c)), (1, 0))]
  | .exp (.log u) => [(u, (1, 0))]
  | w => [(w, (1, 0))]

/-- `z = r + Σ c log w`, with Gaussian rationals `r`, `c`, read off sums, negations and products with numbers. -/
def logLin : CExpr → Option (QI × List (CExpr × QI))
  | .num q => some (q, [])
  | .log w => some (0, logTerm w)
  | .add a b => do
    let p ← logLin a
    let p' ← logLin b
    return (p.1 + p'.1, p.2 ++ p'.2)
  | .neg a => (logLin a).map (lsc (-1, 0))
  | .mul a b => match qiOf a with
    | some q => (logLin b).map (lsc q)
    | none => (qiOf b).bind fun q ↦ (logLin a).map (lsc q)
  | _ => none

lemma linValC_append (l m : List (CExpr × QI)) : linValC (l ++ m) = linValC l + linValC m := by
  simp [linValC]

lemma lsc_val (c : QI) (p : QI × List (CExpr × QI)) :
    (lsc c p).1.toC + linValC (lsc c p).2 = c.toC * (p.1.toC + linValC p.2) := by
  obtain ⟨r, l⟩ := p
  simp only [lsc]
  induction l with
  | nil => simp [linValC]
  | cons t l ih =>
    simp only [linValC, List.map_cons, List.sum_cons, QI.toC_mul] at ih ⊢
    linear_combination ih

lemma logTerm_val (w : CExpr) : linValC (logTerm w) = Complex.log w.val := by
  unfold logTerm
  split
  · rename_i u c
    split_ifs with hc
    · have hc' : c = (c.1, 0) := by ext <;> simp [hc.1]
      simp only [linValC, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      simp only [CExpr.val]
      rw [hc', QI.toC_rat]
      have hr : ((c.1 : ℚ) : ℂ) = (((c.1 : ℚ) : ℝ) : ℂ) := by push_cast; rfl
      have him : (Complex.log u.val * ((c.1 : ℚ) : ℂ)).im = Complex.arg u.val * ((c.1 : ℚ) : ℝ) := by
        rw [hr, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.log_im]; ring
      have h0 : (0 : ℝ) < ((c.1 : ℚ) : ℝ) := by exact_mod_cast hc.2.1
      have h1 : ((c.1 : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hc.2.2
      have ha := Complex.neg_pi_lt_arg u.val
      have hb := Complex.arg_le_pi u.val
      have hpi := Real.pi_pos
      rw [Complex.log_exp (by rw [him]; nlinarith) (by rw [him]; nlinarith), mul_comm]
    · simp [linValC, QI.toC_rat]
  · rename_i u
    simp only [linValC, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, QI.toC_rat, Rat.cast_one,
      one_mul]
    simp only [CExpr.val]
    rw [Complex.log_exp (by rw [Complex.log_im]; exact Complex.neg_pi_lt_arg _)
      (by rw [Complex.log_im]; exact Complex.arg_le_pi _)]
  · simp [linValC, QI.toC_rat]

theorem logLin_val : ∀ {z : CExpr} {p : QI × List (CExpr × QI)}, logLin z = some p → z.val = p.1.toC + linValC p.2
  | .num q, p, h => by
    simp only [logLin, Option.some.injEq] at h; subst h; simp [linValC, CExpr.val]
  | .log w, p, h => by
    simp only [logLin, Option.some.injEq] at h; subst h
    rw [QI.toC_zero, zero_add, logTerm_val, CExpr.val]
  | .add a b, p, h => by
    simp only [logLin] at h
    obtain ⟨p1, hp, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨p2, hp', h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    rw [CExpr.val, logLin_val hp, logLin_val hp', linValC_append, QI.toC_add]; ring
  | .neg a, p, h => by
    simp only [logLin] at h
    obtain ⟨p1, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [CExpr.val, logLin_val hp, lsc_val, show ((-1, 0) : QI) = ((-1 : ℚ), 0) from rfl, QI.toC_rat]; push_cast; ring
  | .mul a b, p, h => by
    simp only [logLin] at h
    split at h
    · rename_i q hq
      obtain ⟨p1, hp, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [CExpr.val, logLin_val hp, lsc_val, qiOf_val hq]
    · obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨p1, hp, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [CExpr.val, logLin_val hp, lsc_val, qiOf_val hq]; ring
  | .inv _, _, h | .exp _, _, h => by simp [logLin] at h

/-- Shown not `0` by its form: nonzero numbers, exponentials, `log a` for a rational `a > 0`, `a ≠ 1`, and
`log (log a)` for such `a` away from `e`, and products, negatives and inverses of these. -/
def nzSyn : CExpr → Bool
  | .num q => decide (q ≠ 0)
  | .exp _ => true
  | .neg a | .inv a => nzSyn a
  | .mul a b => nzSyn a && nzSyn b
  | .log (.num q) => decide (q.2 = 0 ∧ 0 < q.1 ∧ q.1 ≠ 1)
  | .log (.log (.num q)) => decide (q.2 = 0 ∧ 0 < q.1 ∧ q.1 ≠ 1 ∧
      (q.1 < 27182818283 / 10000000000 ∨ 27182818286 / 10000000000 < q.1))
  | _ => false

lemma log_rat_ne {a : ℚ} (h0 : 0 < a) (h1 : a ≠ 1) : Complex.log (a : ℂ) ≠ 0 := by
  rw [show ((a : ℂ)) = ((a : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_log (by exact_mod_cast h0.le)]
  exact_mod_cast Real.log_ne_zero_of_pos_of_ne_one (by exact_mod_cast h0) (by exact_mod_cast h1)

theorem nzSyn_ne : ∀ {w : CExpr}, nzSyn w = true → w.val ≠ 0
  | .num q, h => by
    simp only [nzSyn, decide_eq_true_eq] at h
    rw [CExpr.val, ← QI.toC_zero]; exact fun h0 ↦ h (QI.toC_injective h0)
  | .exp _, _ => by rw [CExpr.val]; exact Complex.exp_ne_zero _
  | .neg a, h => by rw [CExpr.val]; exact neg_ne_zero.2 (nzSyn_ne (w := a) h)
  | .inv a, h => by rw [CExpr.val]; exact inv_ne_zero (nzSyn_ne (w := a) h)
  | .mul a b, h => by
    simp only [nzSyn, Bool.and_eq_true] at h
    rw [CExpr.val]; exact mul_ne_zero (nzSyn_ne h.1) (nzSyn_ne h.2)
  | .log (.num q), h => by
    simp only [nzSyn, decide_eq_true_eq] at h
    rw [CExpr.val, CExpr.val, show q = (q.1, 0) by ext <;> simp [h.1], QI.toC_rat]
    exact log_rat_ne h.2.1 h.2.2
  | .log (.log (.num q)), h => by
    simp only [nzSyn, decide_eq_true_eq] at h
    obtain ⟨h2, h0, h1, he⟩ := h
    rw [CExpr.val, CExpr.val, CExpr.val, show q = (q.1, 0) by ext <;> simp [h2], QI.toC_rat]
    have hz := log_rat_ne h0 h1
    intro hl
    have h1' : Complex.log (q.1 : ℂ) = 1 := by
      have := Complex.exp_log hz; rw [hl, Complex.exp_zero] at this; exact this.symm
    rw [show ((q.1 : ℂ)) = ((q.1 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_log (by exact_mod_cast h0.le)] at h1'
    have hr : Real.log (q.1 : ℝ) = 1 := by exact_mod_cast h1'
    have hq : (q.1 : ℝ) = Real.exp 1 := by
      rw [← hr, Real.exp_log (by exact_mod_cast h0)]
    have := Real.exp_one_gt_d9
    have := Real.exp_one_lt_d9
    rcases he with he | he
    · have : ((q.1 : ℚ) : ℝ) < ((27182818283 / 10000000000 : ℚ) : ℝ) := by exact_mod_cast he
      push_cast at this; linarith
    · have : ((27182818286 / 10000000000 : ℚ) : ℝ) < ((q.1 : ℚ) : ℝ) := by exact_mod_cast he
      push_cast at this; linarith
  | .add _ _, h | .log (.add _ _), h | .log (.neg _), h | .log (.mul _ _), h | .log (.inv _), h | .log (.exp _), h
  | .log (.log (.add _ _)), h | .log (.log (.neg _)), h | .log (.log (.mul _ _)), h | .log (.log (.inv _)), h
  | .log (.log (.exp _)), h | .log (.log (.log _)), h => by simp [nzSyn] at h

/-- `x ^ e` for an integer `e`. -/
def _root_.VerifiedRisch.CExpr.zpowOf (x : CExpr) (e : ℤ) : CExpr :=
  if e = 0 then .num (1, 0) else
  let p := (List.replicate (e.natAbs - 1) x).foldr .mul x
  if 0 < e then p else .inv p

lemma _root_.VerifiedRisch.CExpr.zpowOf_val (x : CExpr) (e : ℤ) : (x.zpowOf e).val = x.val ^ e := by
  have hp : ∀ n : ℕ, ((List.replicate n x).foldr CExpr.mul x).val = x.val ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [List.replicate_succ, List.foldr_cons, CExpr.val, ih, pow_succ' _ (n + 1)]
  unfold CExpr.zpowOf
  split_ifs with h0 h1
  · rw [h0, CExpr.val, QI.toC_rat, zpow_zero, Rat.cast_one]
  all_goals have hn' : e.natAbs - 1 + 1 = e.natAbs := Nat.sub_add_cancel (Int.natAbs_pos.2 h0)
  · rw [hp, hn', ← zpow_natCast, Int.natCast_natAbs, abs_of_pos h1]
  · rw [CExpr.val, hp, hn', ← zpow_natCast, Int.natCast_natAbs, abs_of_neg (lt_of_le_of_ne (not_lt.1 h1) h0), zpow_neg, inv_inv]

/-- `exp (c log a)`: a rational for an integer `c`, a root otherwise. -/
def rootTerm (t : ℚ × ℚ) : CExpr :=
  if t.2.den = 1 then .num (t.1 ^ t.2.num, 0) else .exp (.mul (.log (.num (t.1, 0))) (.num (t.2, 0)))

lemma rootTerm_val (t : ℚ × ℚ) (h : t.1 ≠ 0) : (rootTerm t).val = Complex.exp (t.2 * Complex.log t.1) := by
  unfold rootTerm
  split_ifs with hd
  · rw [CExpr.val, QI.toC_rat]
    have : (t.2 : ℂ) = (t.2.num : ℂ) := by
      rw [← Rat.num_div_den t.2, hd]; push_cast; simp
    rw [this, Complex.exp_int_mul, Complex.exp_log (by exact_mod_cast h)]; push_cast; rfl
  · simp only [CExpr.val, QI.toC_rat]; rw [mul_comm]

/-- A nonzero real rational. -/
def numR : CExpr → Option ℚ
  | .num a => if a.2 = 0 ∧ a.1 ≠ 0 then some a.1 else none
  | _ => none

lemma numR_spec : ∀ {w : CExpr} {a : ℚ}, numR w = some a → w.val = a ∧ a ≠ 0
  | .num q, a, h => by
    simp only [numR] at h; split_ifs at h with h2; cases h
    rw [CExpr.val, show q = (q.1, 0) by ext <;> simp [h2.1], QI.toC_rat]; exact ⟨rfl, h2.2⟩
  | .add _ _, _, h | .neg _, _, h | .mul _ _, _, h | .inv _, _, h | .exp _, _, h | .log _, _, h => by
    simp [numR] at h

/-- `exp (c log w)` as it stands. -/
def expD (w : CExpr) (c : QI) : CExpr := if c = (1, 0) then .exp (.log w) else .exp (.mul (.log w) (.num c))

lemma expD_val (w : CExpr) (c : QI) : (expD w c).val = Complex.exp (c.toC * Complex.log w.val) := by
  unfold expD
  split_ifs with hc
  · subst hc; rw [CExpr.val, CExpr.val, QI.toC_rat]; simp
  · rw [CExpr.val, CExpr.val, CExpr.val, CExpr.val, mul_comm]

/-- `exp (c log w)`: a rational or a root of one for a rational `w`; `wⁿ` for a whole `c = n` when `w` is shown
not `0` by its form (`nzSyn`); the exponential itself otherwise. -/
def expTerm (t : CExpr × QI) : CExpr :=
  match numR t.1 with
  | some a => if t.2.2 = 0 then rootTerm (a, t.2.1) else expD t.1 t.2
  | none => if t.2.2 = 0 ∧ t.2.1.den = 1 ∧ nzSyn t.1 then t.1.zpowOf t.2.1.num else expD t.1 t.2

lemma expTerm_val (t : CExpr × QI) : (expTerm t).val = Complex.exp (t.2.toC * Complex.log t.1.val) := by
  obtain ⟨w, c⟩ := t
  have hc : c.2 = 0 → c = (c.1, 0) := fun h ↦ by ext <;> simp [h]
  unfold expTerm
  split
  · rename_i a ha
    obtain ⟨hw, ha0⟩ := numR_spec ha
    split_ifs with h
    · rw [rootTerm_val _ ha0, hw, hc h, QI.toC_rat]
    · exact expD_val w c
  · split_ifs with h
    · rw [CExpr.zpowOf_val, hc h.1, QI.toC_rat]
      have : ((c.1 : ℚ) : ℂ) = ((c.1.num : ℤ) : ℂ) := by
        rw [← Rat.num_div_den c.1, h.2.1]; push_cast; simp
      rw [this, Complex.exp_int_mul, Complex.exp_log (nzSyn_ne h.2.2)]
    · exact expD_val w c

/-- The product of a list. -/
def prodE : List CExpr → CExpr
  | [] => .num (1, 0)
  | [e] => e
  | e :: l => .mul e (prodE l)

lemma prodE_expTerm : ∀ l : List (CExpr × QI), (prodE (l.map expTerm)).val = Complex.exp (linValC l)
  | [] => by rw [List.map_nil, prodE, CExpr.val, QI.toC_rat]; simp [linValC]
  | [t] => by rw [List.map_cons, List.map_nil, prodE, expTerm_val]; simp [linValC]
  | t :: t' :: l => by
    show (CExpr.mul (expTerm t) (prodE ((t' :: l).map expTerm))).val = _
    rw [CExpr.val, expTerm_val, prodE_expTerm (t' :: l), ← Complex.exp_add]
    simp [linValC]

/-- Exponentials of `r + Σ c log w` written as `e^r ∏ exp (c log w)`, each factor by `expTerm` (roots of
rationals, powers `wⁿ`), everywhere, inside first. -/
def piNorm : CExpr → CExpr
  | .num q => .num q
  | .add a b => .add (piNorm a) (piNorm b)
  | .neg a => .neg (piNorm a)
  | .mul a b => .mul (piNorm a) (piNorm b)
  | .inv a => .inv (piNorm a)
  | .log a => .log (piNorm a)
  | .exp z =>
    let z' := piNorm z
    match logLin z' with
    | some p => if p.2 = [] then .exp z' else
        if p.1 = 0 then prodE (p.2.map expTerm) else .mul (.exp (.num p.1)) (prodE (p.2.map expTerm))
    | none => .exp z'

/-- **`piNorm` keeps the value.** -/
theorem piNorm_val : ∀ e : CExpr, (piNorm e).val = e.val
  | .num q => rfl
  | .add a b => by simp [piNorm, CExpr.val, piNorm_val a, piNorm_val b]
  | .neg a => by simp [piNorm, CExpr.val, piNorm_val a]
  | .mul a b => by simp [piNorm, CExpr.val, piNorm_val a, piNorm_val b]
  | .inv a => by simp [piNorm, CExpr.val, piNorm_val a]
  | .log a => by simp [piNorm, CExpr.val, piNorm_val a]
  | .exp z => by
    have hz := piNorm_val z
    show (match logLin (piNorm z) with
      | some p => if p.2 = [] then CExpr.exp (piNorm z) else
          if p.1 = 0 then prodE (p.2.map expTerm) else .mul (.exp (.num p.1)) (prodE (p.2.map expTerm))
      | none => .exp (piNorm z)).val = Complex.exp z.val
    cases hc : logLin (piNorm z) with
    | some p =>
      have hv := logLin_val hc
      simp only
      split_ifs with h2 h3
      · rw [CExpr.val, hz]
      · rw [prodE_expTerm, ← hz, hv, h3, QI.toC_zero, zero_add]
      · rw [CExpr.val, prodE_expTerm, CExpr.val, CExpr.val, ← Complex.exp_add, ← hv, hz]
    | none => simp only; rw [CExpr.val, hz]

/-- `i`, as a power of a root `exp (log (−1) / n)` with `n` even, if there is one. -/
def rcImag (rs : List RStep) : Option (RC rs.length) :=
  ((rcRoots rs).find? fun t ↦ t.1 = -1 ∧ 2 ∣ t.2.1).map fun t ↦
    CodeEval.zpowC (rcOps rs).O t.2.2 ((t.2.1 / 2 : ℕ) : ℤ)

lemma rcImag_val (rs : List RStep) (h : rcOk rs = true) {ι : RC rs.length} (hι : rcImag rs = some ι) :
    (rcModel rs h).M.val ι = Complex.I := by
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hι
  have hp := List.find?_some ht
  simp only [decide_eq_true_eq] at hp
  obtain ⟨hn, hv⟩ := rcRoots_val rs h t (List.mem_of_find?_eq_some ht)
  obtain ⟨m, hm⟩ := hp.2
  rw [Model.val_zpowC, hv, hp.1, hm, Nat.mul_div_cancel_left m two_pos, ← Complex.exp_int_mul]
  push_cast
  rw [Complex.log_neg_one]
  have hm0 : (m : ℂ) ≠ 0 := by
    have : 0 < m := by omega
    exact_mod_cast this.ne'
  rw [show (m : ℂ) * (↑Real.pi * Complex.I / (2 * (m : ℂ))) = ↑Real.pi / 2 * Complex.I by field_simp]
  exact Complex.exp_pi_div_two_mul_I

/-- The roots whose radicands are not written as rationals, with their degrees and balls. -/
def rcXg : (rs : List RStep) → List (ℕ × RC rs.length × CSeq)
  | [] => []
  | r :: rs => ((match r.ratQ? with
      | some _ => []
      | none => [(r.n, ([rcZero rs.length, rcOne rs.length] : GPoly (RC rs.length)), rootBall rs r)]) ++
      (rcXg rs).map fun g ↦ (g.1, ([g.2.1] : GPoly (RC rs.length)), g.2.2) : List (ℕ × GPoly (RC rs.length) × CSeq))

lemma rcXg_to : ∀ (rs : List RStep) (h : rcOk rs = true), ∀ g ∈ rcXg rs, g.2.2.To ((rcModel rs h).M.val g.2.1)
  | [], _, g, hg => by simp [rcXg] at hg
  | r :: rs, h, g, hg => by
    have hg' : g ∈ ((match r.ratQ? with
        | some _ => []
        | none => [(r.n, ([rcZero rs.length, rcOne rs.length] : GPoly (RC rs.length)), rootBall rs r)]) ++
        (rcXg rs).map fun g ↦ (g.1, ([g.2.1] : GPoly (RC rs.length)), g.2.2) :
          List (ℕ × GPoly (RC rs.length) × CSeq)) := hg
    rcases List.mem_append.1 hg' with hg | hg
    · cases ha : r.ratQ? with
      | some _ => simp only [ha] at hg; exact absurd hg List.not_mem_nil
      | none =>
        simp only [ha] at hg
        have hg2 : g = (r.n, ([rcZero rs.length, rcOne rs.length] : GPoly (RC rs.length)), rootBall rs r) :=
          List.mem_singleton.1 hg
        subst hg2
        have hv := (rcModel_gens (r :: rs) h)
        unfold RCModel.GensOk at hv
        cases hv with
        | cons hv0 _ =>
          exact (rootBall_to (rballs_to (rcOk_cons h).1) (rcOk_cons h).2.2.1).cast hv0.symm
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hg
      have := rcXg_to rs (rcOk_cons h).1 u hu
      refine this.cast ?_
      refine Eq.symm ((RCModel.step_val r (rcModel_ball rs (rcOk_cons h).1) (rcModel_gens rs (rcOk_cons h).1) h _).trans ?_)
      simp [Model.val]

/-- The tower for the expressions `es` over the field with the roots `rs`. -/
def towerR (rs : List RStep) (es : List CExpr) : Tower (RC rs.length) :=
  let d := rcDs rs
  mkTowerX (rcOps rs) (rcCoordsW rs d) (rcOfW rs d) (rcDimW rs d) (rcRoots rs) (rcImag rs) (rcXg rs) es

/-- **The tower over the field with the roots `rs` means what it says** when it passes its checks. -/
theorem soundR (rs : List RStep) (hr : rcOk rs = true) (es : List CExpr) (h : (towerR rs es).check = true) :
    (towerR rs es).Sound (rcω rs) (rcModel rs hr).M where
  alg := rcModel_alg rs hr
  ω_alg := rcω_alg rs hr
  ofCoords v hv := by
    exact rcOf_val rs hr v hv
  expLen := (Tower.check_spec h).2.2.1
  root t ht := rcRoots_val rs hr t ht
  xg g hg := rcXg_to rs hr g hg
  imag _ h' := by
    simp only [towerR, mkTowerX_imag] at h'
    exact rcImag_val rs hr h'
  val_real hp b := by
    refine rcModel_real rs hr (fun r hrs a ha ↦ ?_) _
    obtain ⟨t, ht, rfl⟩ := rcRoots_mem r hrs a ha
    exact hp t ht
  base := (Tower.check_spec h).1
  indep := Tower.indep_of_echelon _ _ (rcω_indep rs hr) (Tower.check_spec h).2.1
  up := (Tower.check_spec h).2.2.2.1
  logs := (Tower.check_spec h).2.2.2.2

/-- **The zero test over the field of the roots in the expression**, after writing exponentials of
rational combinations of logarithms of rationals and of `πi` as roots (`piNorm`) and the check that each root has its factor
(`rcOk`); `zeroAuto` when that check fails or the tower has no code. -/
def zeroRoots (e : CExpr) : Option Bool :=
  let e' := piNorm e
  let rs := rootsFor [e']
  (if rcOk rs then (towerR rs [e']).zeroVerdict e' else none).orElse fun _ ↦ zeroAuto e

/-- **The zero test over the field of the expression's roots is right**, assuming Schanuel's
conjecture. -/
theorem zeroRoots_spec (hS : RTB.Schanuel.Statement) {e : CExpr} {b : Bool} (h : zeroRoots e = some b) :
    b = true ↔ e.val = 0 := by
  unfold zeroRoots at h
  simp only at h
  cases hv : (if rcOk (rootsFor [piNorm e]) = true then
      (towerR (rootsFor [piNorm e]) [piNorm e]).zeroVerdict (piNorm e) else none) with
  | none =>
    rw [hv, Option.orElse_none] at h
    exact zeroAuto_spec hS h
  | some b' =>
    rw [hv, Option.orElse_some, Option.some.injEq] at h
    subst h
    split_ifs at hv with hr
    rw [← piNorm_val e]
    exact Tower.zeroVerdict_spec hS (soundR _ hr [piNorm e]) hv

theorem zeroRoots_eq_zero (hS : RTB.Schanuel.Statement) {e : CExpr} (h : zeroRoots e = some true) :
    e.val = 0 := (zeroRoots_spec hS h).1 rfl

theorem zeroRoots_ne_zero (hS : RTB.Schanuel.Statement) {e : CExpr} (h : zeroRoots e = some false) :
    e.val ≠ 0 := fun h0 ↦ Bool.false_ne_true ((zeroRoots_spec hS h).2 h0)

end VerifiedRisch.CTower
