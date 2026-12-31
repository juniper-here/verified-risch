import RischTragerBronstein.Computable.GHermiteComplete

/-!
# Hermite reduction with one denominator

RTB's `GPoly.hermite` multiplies the denominators `D⁻, D⁻⁻, …` of the successive rational parts,
although each divides the one before. `hermiteS` runs the same reduction over the first of them,
so for `D = q ^ m` the rational part has denominator `q ^ (m - 1)` and not
`q ^ (m (m - 1) / 2)`. The remaining fraction `b / s` is the same code (`hermiteS_b`,
`hermiteS_s`), and the certificate `hermiteCheck` passes whenever it does for `hermite`
(`hermiteCheck_hermiteS`).
-/

open Polynomial Differential

namespace VerifiedRisch

variable {α : Type*}

section Ops

variable (O : COps α) (w : GPoly α)

/-- `GPoly.hermiteLoop` over the fixed denominator `gd`, a multiple of `Dm`. -/
def hermiteLoopS : ℕ → GPoly α → GPoly α → GPoly α → GPoly α → GPoly α → GPoly.HermiteResult α
  | 0, gn, gd, A, Ds, Dm => ⟨gn, gd, A, GPoly.mul O Ds Dm⟩
  | fuel + 1, gn, gd, A, Ds, Dm =>
    if (GPoly.trim O Dm).length ≤ 1 then
      ⟨GPoly.trim O gn, GPoly.trim O gd, GPoly.trim O A, GPoly.trim O (GPoly.mul O Ds Dm)⟩
    else
      let Dm2 := GPoly.gcd O Dm (GPoly.derivX O Dm)
      let Dms := GPoly.div O Dm Dm2
      let BC := GPoly.solveBezout O
        (GPoly.neg O (GPoly.div O (GPoly.mul O Ds (GPoly.derivT O w Dm)) Dm)) Dms A
      let A' := GPoly.sub O BC.2 (GPoly.div O (GPoly.mul O (GPoly.derivT O w BC.1) Ds) Dms)
      hermiteLoopS fuel (GPoly.add O gn (GPoly.mul O BC.1 (GPoly.div O gd Dm))) gd A' Ds Dm2

/-- Hermite reduction of `A / D` in `K(t)`, with rational part over `gcd D D'`. -/
def hermiteS (A D : GPoly α) : GPoly.HermiteResult α :=
  let Dm := GPoly.gcd O D (GPoly.derivX O D)
  hermiteLoopS O w D.length [] Dm A (GPoly.div O D Dm) Dm

lemma hermiteLoopS_bs (n : ℕ) : ∀ gn gd gn' gd' A Ds Dm : GPoly α,
    (hermiteLoopS O w n gn gd A Ds Dm).b = (GPoly.hermiteLoop O w n gn' gd' A Ds Dm).b ∧
      (hermiteLoopS O w n gn gd A Ds Dm).s = (GPoly.hermiteLoop O w n gn' gd' A Ds Dm).s := by
  induction n with
  | zero => intros; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intros
    simp only [hermiteLoopS, GPoly.hermiteLoop]
    split_ifs
    · exact ⟨rfl, rfl⟩
    · exact ih _ _ _ _ _ _ _

lemma hermiteS_b (A D : GPoly α) : (hermiteS O w A D).b = (GPoly.hermite O w A D).b :=
  (hermiteLoopS_bs O w _ _ _ _ _ _ _ _).1

lemma hermiteS_s (A D : GPoly α) : (hermiteS O w A D).s = (GPoly.hermite O w A D).s :=
  (hermiteLoopS_bs O w _ _ _ _ _ _ _ _).2

/-- The squarefree denominator Hermite reduction leaves does not depend on the numerator. -/
lemma hermiteLoopS_s (n : ℕ) : ∀ gn gd A gn' gd' A' Ds Dm : GPoly α,
    (hermiteLoopS O w n gn gd A Ds Dm).s = (hermiteLoopS O w n gn' gd' A' Ds Dm).s := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intros
    simp only [hermiteLoopS]
    split_ifs
    · rfl
    · exact ih _ _ _ _ _ _ _ _

lemma hermiteS_s_eq (A A' D : GPoly α) : (hermiteS O w A D).s = (hermiteS O w A' D).s :=
  hermiteLoopS_s O w _ _ _ _ _ _ _ _ _

end Ops

variable {K : Type*} [Field K] [Differential K] {O : COps α} (M : CField α K O)

local notation "tp" => GPoly.toPoly M

/-- Both loops compute the same fraction. -/
lemma hermiteLoopS_frac (w : GPoly α) (n : ℕ) : ∀ gn gd gn' gd' A Ds Dm : GPoly α,
    tp gd ≠ 0 → tp gd' ≠ 0 → tp Dm ∣ tp gd → tp gn * tp gd' = tp gn' * tp gd →
    tp (hermiteLoopS O w n gn gd A Ds Dm).gd ≠ 0 ∧
      tp (hermiteLoopS O w n gn gd A Ds Dm).gn *
          tp (GPoly.hermiteLoop O w n gn' gd' A Ds Dm).gd =
        tp (GPoly.hermiteLoop O w n gn' gd' A Ds Dm).gn *
          tp (hermiteLoopS O w n gn gd A Ds Dm).gd := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ h _ _ hf; exact ⟨h, hf⟩
  | succ n ih =>
    intro gn gd gn' gd' A Ds Dm h h' hd hf
    simp only [hermiteLoopS, GPoly.hermiteLoop]
    split_ifs
    · simp only [GPoly.toPoly_trim]
      exact ⟨h, hf⟩
    · have hm : tp Dm ≠ 0 := fun h0 ↦ h (by simpa [h0] using hd)
      have hq : tp gd = tp (GPoly.div O gd Dm) * tp Dm := GPoly.div_mul_of_dvd M gd Dm hm hd
      refine ih _ _ _ _ _ _ _ h (by rw [GPoly.toPoly_mul]; exact mul_ne_zero h' hm)
        ((by rw [GPoly.toPoly_gcd]; exact (GPoly.egcd_dvd M Dm _).1 : _ ∣ tp Dm).trans hd) ?_
      simp only [GPoly.toPoly_add, GPoly.toPoly_mul]
      generalize tp (GPoly.solveBezout O _ _ A).1 = B
      linear_combination tp Dm * hf - tp gd' * B * hq

/-- The certificate only sees the fraction `gn / gd`. -/
lemma hermiteCheck_congr [CharZero K] (w A D : GPoly α) (r r' : GPoly.HermiteResult α)
    (h : GPoly.hermiteCheck O w A D r = true) (hd : tp r'.gd ≠ 0)
    (hf : tp r'.gn * tp r.gd = tp r.gn * tp r'.gd) (hb : r'.b = r.b) (hs : r'.s = r.s) :
    GPoly.hermiteCheck O w A D r' = true := by
  rw [GPoly.hermiteCheck_iff M] at h ⊢
  obtain ⟨hD, hg, hs0, hid, hsq⟩ := h
  rw [hb, hs]
  refine ⟨hD, hd, hs0, ?_, hsq⟩
  have hf' := congrArg (implicitDeriv (tp w)) hf
  simp only [Derivation.leibniz, smul_eq_mul] at hf'
  refine mul_left_cancel₀ (mul_ne_zero hg hg) ?_
  generalize implicitDeriv (tp w) (tp r.gn) = n₁ at *
  generalize implicitDeriv (tp w) (tp r.gd) = g₁ at *
  generalize implicitDeriv (tp w) (tp r'.gn) = n₂ at *
  generalize implicitDeriv (tp w) (tp r'.gd) = g₂ at *
  linear_combination (tp r'.gd * tp r'.gd) * hid -
    (tp r.gd * tp r'.gd * tp D * tp r.s) * hf' +
    (tp D * tp r.s * (tp r.gd * g₂ + tp r'.gd * g₁)) * hf

/-- **`hermiteS` passes its certificate** when all irreducible factors of `D` are normal. -/
theorem hermiteCheck_hermiteS [CharZero K] (w A D : GPoly α)
    (hn : ∀ p : K[X], Irreducible p → p ∣ tp D → ¬p ∣ implicitDeriv (tp w) p) (hD : tp D ≠ 0) :
    GPoly.hermiteCheck O w A D (hermiteS O w A D) = true := by
  have hG : tp (GPoly.gcd O D (GPoly.derivX O D)) ∣ tp D := by
    rw [GPoly.toPoly_gcd]; exact (GPoly.egcd_dvd M D _).1
  have h := hermiteLoopS_frac M w D.length [] (GPoly.gcd O D (GPoly.derivX O D)) [] [O.one] A
    (GPoly.div O D (GPoly.gcd O D (GPoly.derivX O D))) (GPoly.gcd O D (GPoly.derivX O D))
    (fun h0 ↦ hD (by simpa [h0] using hG)) (by simp [M.sem_one]) dvd_rfl (by simp)
  exact hermiteCheck_congr M w A D _ _ (GPoly.hermiteCheck_hermite M w A D hn hD) h.1 h.2
    (hermiteS_b O w A D) (hermiteS_s O w A D)

end VerifiedRisch
