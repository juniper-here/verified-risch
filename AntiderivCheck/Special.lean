import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The table of functions

The elementary functions that the checker knows besides `exp`, `log` and roots, each with its derivative, and
the values of the symbolic parameters.
-/

namespace AntiderivCheck

/-- Primes that belong to the parameters. -/
def parPrime (i : ℕ) : Option ℕ :=
  [23, 29, 19, 17, 13, 11, 47, 53, 43, 41, 37, 31, 73, 79, 71, 67, 61, 59, 103, 107, 101, 97, 89, 83, 137, 139, 131, 127, 113, 109, 167, 173,
  163, 157, 151, 149, 197, 199, 193, 191, 181, 179, 233, 239, 229, 227, 223, 211, 269, 271, 263, 257, 251, 241, 307, 311, 293, 283, 281, 277][i]?

/-- Which number stands for the parameter `i`, with `p = parPrime i`: `none` for `log (log p)`, `some m` for `(log p) ^ m`, which has an `m`-th root. -/
def parPow (i : ℕ) : Option ℕ := [some 1, none, some 2, some 3, some 4, some 6].getD (i % 6) none

/-- A number near which the value of the parameter `i` is taken, in millionths. -/
def parNear (i : ℕ) : Option ℤ :=
  [3135494, 1214110, 8669721, 22742481, 43282783, 190099629, 3850148, 1378840, 14146626, 51212452, 170008432, 1639804355, 4290459, 1474637,
  18170440, 74336611, 285585797, 4596081774, 4634729, 1541765, 21299337, 95739462, 405936120, 7444748284, 4919981, 1596246, 23767549,
  113674414, 499441846, 10660702718, 5117994, 1639636, 25946291, 129266067, 633684811, 15699139390, 5283204, 1666443, 27695908, 144891190,
  730316649, 19484591094, 5451038, 1700460, 29525335, 159656728, 854831790, 23497819102, 5594711, 1723145, 31048901, 170868513, 932119379,
  27224713527, 5726848, 1747423, 32264361, 179926437, 1010670439, 31643169909][i]?

/-- It as a floating-point number. -/
def parFloat (i : ℕ) : Float := ((parNear i).elim 0 Float.ofInt) / 1000000

/-- Values of the symbolic parameters, those with a `parNear` within a millionth of it. A theorem for all `ParVal` is one for all parameters in
these intervals. -/
class ParVal where
  val : ℕ → ℝ
  near : ∀ i c, parNear i = some c → (c - 1 : ℝ) / 10 ^ 6 ≤ val i ∧ val i ≤ (c + 1 : ℝ) / 10 ^ 6

/-- There are such values, so a theorem for all `ParVal` says something. -/
theorem ParVal.nonempty : Nonempty ParVal :=
  ⟨{ val := fun i => ((parNear i).getD 0 : ℝ) / 10 ^ 6
     near := fun i c h => by rw [h, Option.getD_some]; constructor <;> gcongr <;> linarith }⟩

/-- Unary functions with a table entry. `par i` is a symbolic parameter, whatever the argument. -/
inductive Fn where
  | sin | cos | sinh | cosh | arctan | arcsin | arsinh | artanh
  | par (i : ℕ)
  deriving DecidableEq, Repr

namespace Fn

variable [ParVal]

/-- The function. `log` is `log |·|` here, so `artanh` is defined for every argument other than `±1`; between `-1` and `1` it is
`Real.artanh` (`val_artanh`). -/
noncomputable def val : Fn → ℝ → ℝ
  | sin => Real.sin
  | cos => Real.cos
  | sinh => Real.sinh
  | cosh => Real.cosh
  | arctan => Real.arctan
  | arcsin => Real.arcsin
  | arsinh => Real.arsinh
  | artanh => fun u => Real.log ((1 + u) / (1 - u)) / 2
  | par i => fun _ => ParVal.val i

/-- Where the derivative rule applies. -/
def Dom : Fn → ℝ → Prop
  | arcsin, u => 0 < 1 - u ^ 2
  | artanh, u => u ^ 2 ≠ 1
  | _, _ => True

/-- The derivative. -/
noncomputable def der : Fn → ℝ → ℝ
  | sin, u => Real.cos u
  | cos, u => -Real.sin u
  | sinh, u => Real.cosh u
  | cosh, u => Real.sinh u
  | arctan, u => 1 / (1 + u ^ 2)
  | arcsin, u => 1 / √(1 - u ^ 2)
  | arsinh, u => 1 / √(1 + u ^ 2)
  | artanh, u => 1 / (1 - u ^ 2)
  | par _, _ => 0

theorem val_artanh {u : ℝ} (h : u ∈ Set.Icc (-1) 1) : artanh.val u = Real.artanh u := by
  rw [Real.artanh_eq_half_log h]; simp only [val]; ring

theorem one_add_ne {u : ℝ} (h : u ^ 2 ≠ 1) : 1 + u ≠ 0 := fun h' => h (by rw [show u = -1 by linarith]; norm_num)
theorem one_sub_ne {u : ℝ} (h : u ^ 2 ≠ 1) : 1 - u ≠ 0 := fun h' => h (by rw [show u = 1 by linarith]; norm_num)

theorem hasDerivAt (f : Fn) {u : ℝ} (h : f.Dom u) : HasDerivAt f.val (f.der u) u := by
  cases f with
  | sin => exact Real.hasDerivAt_sin u
  | cos => exact Real.hasDerivAt_cos u
  | sinh => exact Real.hasDerivAt_sinh u
  | cosh => exact Real.hasDerivAt_cosh u
  | arctan => exact Real.hasDerivAt_arctan u
  | arcsin =>
    have h' : 0 < 1 - u ^ 2 := h
    exact Real.hasDerivAt_arcsin (by rintro rfl; norm_num at h') (by rintro rfl; norm_num at h')
  | arsinh => simpa [val, der, one_div] using Real.hasDerivAt_arsinh u
  | artanh =>
    have h2 := one_add_ne h
    have h3 := one_sub_ne h
    have a1 : HasDerivAt (fun y => (1 + y) / (1 - y)) ((1 * (1 - u) - (1 + u) * -1) / (1 - u) ^ 2) u :=
      ((hasDerivAt_id u).const_add 1).div ((hasDerivAt_id u).const_sub 1) h3
    refine ((a1.log (div_ne_zero h2 h3)).div_const 2).congr_deriv ?_
    have : (1 - u ^ 2) = (1 + u) * (1 - u) := by ring
    simp only [der]; rw [this]; field_simp; ring
  | par i => exact hasDerivAt_const u _

/-- The domain condition is open. -/
theorem isOpen_dom (f : Fn) : IsOpen {u | f.Dom u} := by
  cases f
  case arcsin => exact isOpen_lt continuous_const (by fun_prop)
  case artanh => exact isOpen_ne_fun (by fun_prop) continuous_const
  all_goals exact isOpen_univ

end Fn

end AntiderivCheck
