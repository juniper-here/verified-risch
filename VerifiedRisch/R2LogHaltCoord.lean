import VerifiedRisch.R2LogHaltCert
import VerifiedRisch.R2LogHaltRes
import VerifiedRisch.R2LogHaltGlobal
import VerifiedRisch.R2LogHaltShape
import VerifiedRisch.CurveDecide
import VerifiedRisch.R2LogPartT

/-!
# N7b halting, steps 6-9: pieces of the assembly

* `mapM_isSome`: a `mapM` of total-on-the-list partial functions succeeds;
* `coordT_isSome`: a coordinate answers once some size `B < Bmax` finds a multiplier and `certOK`
  holds for every lift;
* `pos_baseGenus`: a passing global certificate that is not of genus `0` has `0 < baseGenus`
  (the check forces `Σ δ + 1 ≥ n`).
-/

open Polynomial

namespace VerifiedRisch.R2

lemma mapM_isSome {β γ : Type*} {f : β → Option γ} :
    ∀ {xs : List β}, (∀ x ∈ xs, (f x).isSome) → (xs.mapM f).isSome := by
  intro xs
  induction xs with
  | nil => intro _; simp
  | cons x xs ih =>
    intro h
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h x List.mem_cons_self)
    obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.1 (ih fun x' hx' ↦ h x' (List.mem_cons_of_mem _ hx'))
    rw [List.mapM_cons]
    simp [hy, hys]

lemma le_sum_of_norm : ∀ (n : ℕ) (δ : ℕ → ℕ), (∀ j < n, j = 0 ∨ 1 ≤ δ j) →
    n ≤ (∑ j ∈ Finset.range n, δ j) + 1 := by
  intro n
  induction n with
  | zero => intro δ _; omega
  | succ n ih =>
    intro δ h
    rw [Finset.sum_range_succ]
    have := ih δ fun j hj ↦ h j (by omega)
    rcases h n (by omega) with h0 | h1
    · subst h0; omega
    · omega

open Curves CPoly Sup in
/-- A passing global certificate that is not of genus `0` has positive base genus. -/
lemma pos_baseGenus {F : Type*} [Field F] [DecidableEq F] (T : GlobalCert F)
    (hn : normCheck T.n T.I = true)
    (hg : ¬ (∑ j ∈ Finset.range T.n, T.I.δL.getD j 0) + 1 = T.n) : 0 < baseGenus T := by
  have h : ∀ j < T.n, j = 0 ∨ 1 ≤ T.I.δL.getD j 0 := by
    simp only [normCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at hn
    exact hn.2
  have := le_sum_of_norm T.n (fun j ↦ T.I.δL.getD j 0) h
  unfold baseGenus
  omega

open CPoly Sup Curves Puis NFC EllQuad.QCoords GPoly Ech in
/-- **A coordinate answers** once some size `B < Bmax` finds a multiplier and `certOK` holds for
every lift. -/
lemma coordT_isSome {α : Type*} (O : COps α) (n : ℕ) {M : CPoly ℚ}
    [Fact (Irreducible (CPoly.toPoly M))] (fs : Row α) (oW oI : Ord α) (T : List (List (Row α)))
    (D : GPoly α) (Js : List (Idl α)) (rs : List α) (emb : α → NF M) (P : CurveProb (NF M))
    (Tg : GlobalCert (NF M)) (ζf : NF M × BranchCert (NF M) → NF M) (Bmax : ℕ)
    (j₀ : Fin (dim (NF M)))
    (hB : ∃ B < Bmax, (mmSearch Tg P ζf j₀ B).isSome)
    (hcert : ∀ t, certOK D rs emb (liftP P t) Tg (PlCert.cert (liftP P t) ζf j₀)
      ((liftP P t).pts.map (PlCert.eLP (liftP P t) ζf j₀)) (PlCert.sP (liftP P t) ζf j₀) j₀ = true) :
    (coordT O n fs oW oI T D Js rs emb P Tg ζf Bmax j₀).isSome := by
  classical
  unfold coordT
  have hfs : ((List.range Bmax).findSome? fun B ↦
      (mmSearch Tg P ζf j₀ B).map fun mm ↦ (B, mm)).isSome := by
    rw [List.findSome?_isSome_iff]
    obtain ⟨B, hB, hs⟩ := hB
    exact ⟨B, List.mem_range.2 hB, by simpa using hs⟩
  obtain ⟨⟨B, mm⟩, hBm⟩ := Option.isSome_iff_exists.1 hfs
  rw [hBm]
  dsimp only
  rw [if_pos (hcert _)]
  rfl

end VerifiedRisch.R2
