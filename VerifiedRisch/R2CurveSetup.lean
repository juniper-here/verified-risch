import VerifiedRisch.R2CurveSem
import VerifiedRisch.R2CurveInst
import VerifiedRisch.R2CurveFix
import VerifiedRisch.R2RdeAnsRows
import VerifiedRisch.R2AnsCode

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-!
# The inner `Setup` of a reduced residue algebra (milestone H6)

From a found primitive element `v` with characteristic polynomial `m`: `θ = L Z` satisfies the
monic equation `fs` over `k[X]` (`inner_setup`), `fsⱼ = Lⁿ⁻ʲ mⱼ` (`alg_rsem_fs`).
-/

open Polynomial Differential

namespace VerifiedRisch.R2

open GPoly Ech

variable {β : Type*} (Pi : RischOps β) (n : ℕ) {O : COps (GFrac β)}

/-- What `inner … = some I` says. -/
lemma inner_some {c : List (List (List (GFrac β)))} {cand : List (List (GFrac β))} {N : ℕ}
    {I : Inner β} (h : inner n Pi O c cand N = some I) :
    ∃ m, primEltC n O c cand N = some (I.v, m) ∧
      I.L = (List.range n).foldl (fun l i ↦ lcmP Pi.O l (fixDen Pi (m.getD i O.zero)).2)
        [Pi.O.one] ∧
      I.fs = (List.range n).map (fun i ↦ GPoly.trim Pi.O (GPoly.mul Pi.O (GPoly.mul Pi.O
        (fixDen Pi (m.getD i O.zero)).1 (GPoly.div Pi.O I.L (fixDen Pi (m.getD i O.zero)).2))
        (gpow Pi.O I.L (n - i - 1)))) ∧
      normBasis Pi.O n I.fs = some (I.o, I.e) := by
  unfold inner at h
  rcases hp : primEltC n O c cand N with _ | ⟨v, m⟩
  · simp [hp] at h
  · simp only [hp] at h
    dsimp only [bind, Option.bind, pure] at h
    split at h
    · exact absurd h (by simp)
    · rename_i p' hb
      obtain rfl := Option.some.inj h
      exact ⟨m, rfl, rfl, rfl, hb⟩

section Coeffs

variable {κ : Type*} [Field κ] [Differential κ] [CharZero κ] (R : RischField κ Pi)

local notation "tp" => GPoly.toPoly R.M

/-- A folded `lcmP` over `range n` is a nonzero common multiple. -/
lemma tp_foldl_lcm (d : ℕ → GPoly β) (hd : ∀ i, tp (d i) ≠ 0) :
    tp ((List.range n).foldl (fun l i ↦ lcmP Pi.O l (d i)) [Pi.O.one]) ≠ 0 ∧
    ∀ i < n, tp (d i) ∣ tp ((List.range n).foldl (fun l i ↦ lcmP Pi.O l (d i)) [Pi.O.one]) := by
  have h1 : tp ([Pi.O.one] : GPoly β) ≠ 0 := by simp [R.M.sem_one]
  obtain ⟨h0, -, h2⟩ := foldl_lcmP R.M ((List.range n).map fun i ↦ (d i, ([] : Row β)))
    [Pi.O.one] h1 (by
      intro c hc
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
      exact hd i)
  rw [List.foldl_map] at h0 h2
  refine ⟨h0, fun i hi ↦ ?_⟩
  have := h2 (d i, ([] : Row β)) (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
  exact this

/-- The coefficients of the scaled curve: `fsᵢ = Lⁿ⁻ⁱ mᵢ`. -/
lemma alg_tp_fs (x : GFrac β) (L : GPoly β)
    (hdv : tp (fixDen Pi x).2 ∣ tp L) (j : ℕ) :
    algebraMap κ[X] (RatFunc κ) (tp (GPoly.trim Pi.O (GPoly.mul Pi.O (GPoly.mul Pi.O
      (fixDen Pi x).1 (GPoly.div Pi.O L (fixDen Pi x).2)) (gpow Pi.O L j)))) =
      GFrac.sem R.M (fixDen Pi x) * algebraMap κ[X] (RatFunc κ) (tp L) ^ (j + 1) := by
  have hb := toPoly_fixDen_snd_ne Pi R.M x
  have e := GPoly.div_mul_of_dvd R.M L (fixDen Pi x).2 hb hdv
  simp only [GPoly.toPoly_trim, GPoly.toPoly_mul, toPoly_gpow R.M]
  have hb' : algebraMap κ[X] (RatFunc κ) (tp (fixDen Pi x).2) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective κ[X] (RatFunc κ))).2 hb
  have e' := congrArg (algebraMap κ[X] (RatFunc κ)) e
  simp only [map_mul, map_pow] at e' ⊢
  unfold GFrac.sem
  have : tp (GPoly.div Pi.O L (fixDen Pi x).2) = tp (GPoly.divMod Pi.O L (fixDen Pi x).2).1 := rfl
  rw [this]
  field_simp
  linear_combination (-(algebraMap κ[X] (RatFunc κ) (tp (fixDen Pi x).1) *
    algebraMap κ[X] (RatFunc κ) (tp L) ^ j)) * e'

/-- The coefficients of the scaled curve, with `tp` of `rsem`. -/
lemma getD_fs (f : ℕ → GPoly β) {j : ℕ} (hj : j < n) :
    ((List.range n).map f).getD j [] = f j := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

end Coeffs

section SetupSec

variable {κ : Type*} [Field κ] [Differential κ] [CharZero κ] (R : RischField κ Pi)
  [Differential (RatFunc κ)] (M : CField (GFrac β) (RatFunc κ) O)
  {A : Type*} [CommRing A] [Algebra (RatFunc κ) A] [Algebra κ[X] A]
  [IsScalarTower κ[X] (RatFunc κ) A] (b : Module.Basis (Fin n) (RatFunc κ) A)
  [CharZero (RatFunc κ)] {c : List (List (List (GFrac β)))} {cand : List (List (GFrac β))}
  {v : List (GFrac β)} {m : GPoly (GFrac β)}

/-- The characteristic polynomial of a found primitive element is monic of degree `n`. -/
lemma primElt_monic (hc : IsTable M n b c) (h : primEltC n O c cand (n ^ 3) = some (v, m)) :
    (GPoly.toPoly M m).Monic ∧ (GPoly.toPoly M m).natDegree = n := by
  haveI := Module.Finite.of_basis b
  obtain ⟨h1, -⟩ := charpoly_of_primEltC M n b hc h
  have hmon : (GPoly.toPoly M m).Monic := h1 ▸ LinearMap.charpoly_monic _
  refine ⟨hmon, ?_⟩
  rw [← h1, ← LinearMap.charpoly_toMatrix _ b, Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin]

omit [CharZero κ] in
lemma alg_eq (p : κ[X]) :
    algebraMap κ[X] A p = algebraMap (RatFunc κ) A (algebraMap κ[X] (RatFunc κ) p) :=
  IsScalarTower.algebraMap_apply κ[X] (RatFunc κ) A p

/-- **The scaled coefficients**: `fsⱼ = Lⁿ⁻ʲ mⱼ`, in `A`. -/
lemma alg_rsem_fs (k : ℕ) (hsem : ∀ q, M.sem q = GFrac.sem R.M q) (L : GPoly β) (fs : Row β)
    (hLd : ∀ i < k + 1, GPoly.toPoly R.M (fixDen Pi (m.getD i O.zero)).2 ∣ GPoly.toPoly R.M L)
    (hfs : fs = (List.range (k + 1)).map (fun i ↦ GPoly.trim Pi.O (GPoly.mul Pi.O
        (GPoly.mul Pi.O (fixDen Pi (m.getD i O.zero)).1
          (GPoly.div Pi.O L (fixDen Pi (m.getD i O.zero)).2))
        (gpow Pi.O L (k + 1 - i - 1))))) {j : ℕ} (hj : j < k + 1) :
    algebraMap κ[X] A (rsem R.M fs j) = algebraMap (RatFunc κ) A ((GPoly.toPoly M m).coeff j) *
      algebraMap κ[X] A (GPoly.toPoly R.M L) ^ (k + 1 - j) := by
  rw [rsem, ent, hfs, getD_fs (k + 1) _ hj, alg_eq,
    alg_tp_fs Pi R (m.getD j O.zero) L (hLd j hj), sem_fixDen Pi R.M, ← hsem, coeff_toPoly_sem M,
    show k + 1 - j - 1 + 1 = k + 1 - j by omega]
  simp only [alg_eq (A := A), map_mul, map_pow]

/-- `θ = L Z` has independent powers over `K` when `Z` has. -/
theorem scaled_li {L : GPoly β} {Z : A} (hZ : LinearIndependent (RatFunc κ) fun j : Fin n ↦ Z ^ (j : ℕ))
    (hL0 : GPoly.toPoly R.M L ≠ 0) :
    LinearIndependent (RatFunc κ) fun j : Fin n ↦ (algebraMap κ[X] A (GPoly.toPoly R.M L) * Z) ^ (j : ℕ) := by
  have ha : algebraMap κ[X] (RatFunc κ) (GPoly.toPoly R.M L) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective κ[X] (RatFunc κ))).2 hL0
  have h2 := hZ.units_smul fun j : Fin n ↦ (Units.mk0 _ ha) ^ (j : ℕ)
  convert h2 using 1
  funext j
  show _ = (Units.mk0 _ ha ^ (j : ℕ)) • Z ^ (j : ℕ)
  rw [Units.smul_def, Algebra.smul_def]
  simp only [mul_pow, alg_eq (A := A), map_pow, Units.val_pow_eq_pow_val, Units.val_mk0]

/-- `θ = L v` has independent powers over `K`. -/
theorem theta_li {L : GPoly β} (hc : IsTable M n b c)
    (hp : primEltC n O c cand (n ^ 3) = some (v, m)) (hL0 : GPoly.toPoly R.M L ≠ 0) :
    LinearIndependent (RatFunc κ) fun j : Fin n ↦
      (algebraMap κ[X] A (GPoly.toPoly R.M L) * eltB M n b v) ^ (j : ℕ) :=
  haveI := Module.Finite.of_basis b
  scaled_li Pi n R (powers_linearIndependent M n b hc hp) hL0

/-- **The scaled equation**: for a root `Z` of a monic `m` of degree `n`, `θ = L Z` satisfies `fs`. -/
theorem scaled_setup (k : ℕ) (hsem : ∀ q, M.sem q = GFrac.sem R.M q) {Z : A} (hmon : (GPoly.toPoly M m).Monic)
    (hdeg : (GPoly.toPoly M m).natDegree = k + 1) (hv0 : aeval Z (GPoly.toPoly M m) = 0)
    (hZ : LinearIndependent (RatFunc κ) fun j : Fin (k + 1) ↦ Z ^ (j : ℕ)) (L : GPoly β) (hL : L = scaleDen (k + 1) Pi O m)
    (fs : Row β) (hfs : fs = scaleRow (k + 1) Pi O L m) :
    Setup R.M (algebraMap κ[X] A (GPoly.toPoly R.M L) * Z) k fs := by
  obtain ⟨hL0, hLd⟩ := tp_foldl_lcm Pi (k + 1) R (fun i ↦ (fixDen Pi (m.getD i O.zero)).2)
    (fun i ↦ toPoly_fixDen_snd_ne Pi R.M _)
  rw [scaleDen] at hL
  rw [scaleRow] at hfs
  rw [← hL] at hL0 hLd
  rw [hmon.as_sum, hdeg] at hv0
  simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C] at hv0
  have hlen : fs.length = k + 1 := by rw [hfs]; simp
  refine ⟨fun j hj ↦ ?_, ?_, ?_⟩
  · simp only [rsem, ent]
    rw [List.getD_eq_default _ _ (by omega)]
    simp
  · have hterm : ∀ j ∈ Finset.range (k + 1),
        algebraMap κ[X] A (rsem R.M fs j) * (algebraMap κ[X] A (GPoly.toPoly R.M L) * Z) ^ j =
        algebraMap κ[X] A (GPoly.toPoly R.M L) ^ (k + 1) *
          (algebraMap (RatFunc κ) A ((GPoly.toPoly M m).coeff j) * Z ^ j) := by
      intro j hj
      have hj := Finset.mem_range.1 hj
      rw [alg_rsem_fs Pi R M k hsem L fs hLd hfs hj]
      simp only [alg_eq (A := A), mul_pow]
      have hpow : algebraMap (RatFunc κ) A (algebraMap κ[X] (RatFunc κ) (GPoly.toPoly R.M L)) ^
          (k + 1) = algebraMap (RatFunc κ) A (algebraMap κ[X] (RatFunc κ)
          (GPoly.toPoly R.M L)) ^ (k + 1 - j) * algebraMap (RatFunc κ) A
          (algebraMap κ[X] (RatFunc κ) (GPoly.toPoly R.M L)) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hpow]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_pow]
    have hv1 : ∑ j ∈ Finset.range (k + 1), algebraMap (RatFunc κ) A ((GPoly.toPoly M m).coeff j) *
        Z ^ j = -Z ^ (k + 1) := by
      linear_combination hv0
    rw [hv1]
    ring
  · exact (scaled_li Pi (k + 1) R hZ hL0).restrict_scalars (fun x y h ↦
      IsFractionRing.injective κ[X] (RatFunc κ) (by
        simpa [Algebra.algebraMap_eq_smul_one] using h))

/-- **The inner `Setup`**: `θ = L Z` satisfies the scaled equation `fs`. -/
theorem inner_setup (k : ℕ) (hsem : ∀ q, M.sem q = GFrac.sem R.M q) (hn : n = k + 1)
    (hc : IsTable M n b c) (hp : primEltC n O c cand (n ^ 3) = some (v, m)) (L : GPoly β)
    (hL : L = (List.range n).foldl (fun l i ↦ lcmP Pi.O l (fixDen Pi (m.getD i O.zero)).2)
        [Pi.O.one]) (fs : Row β)
    (hfs : fs = (List.range n).map (fun i ↦ GPoly.trim Pi.O (GPoly.mul Pi.O (GPoly.mul Pi.O
        (fixDen Pi (m.getD i O.zero)).1 (GPoly.div Pi.O L (fixDen Pi (m.getD i O.zero)).2))
        (gpow Pi.O L (n - i - 1))))) :
    Setup R.M (algebraMap κ[X] A (GPoly.toPoly R.M L) * eltB M n b v) k fs := by
  subst hn
  haveI := Module.Finite.of_basis b
  obtain ⟨hmon, hdeg⟩ := primElt_monic (k + 1) M b hc hp
  obtain ⟨h1, -⟩ := charpoly_of_primEltC M (k + 1) b hc hp
  exact scaled_setup Pi R M k hsem hmon hdeg (aeval_eq_zero_of_charpoly (eltB M (k + 1) b v) h1)
    (powers_linearIndependent M (k + 1) b hc hp) L hL fs hfs

end SetupSec


end VerifiedRisch.R2
