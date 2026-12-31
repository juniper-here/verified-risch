import AntiderivCheck.Special

/-!
# Odd and even table functions
-/

namespace AntiderivCheck

namespace Fn

/-- Is it odd by the table? -/
def isOdd : Fn → Bool
  | cos | cosh | par _ => false
  | _ => true

/-- Is it even by the table? -/
def isEven (f : Fn) : Bool := f = cos || f = cosh

variable [ParVal]

theorem val_neg_odd {f : Fn} (h : f.isOdd) (u : ℝ) : f.val (-u) = -f.val u := by
  cases f <;> simp only [isOdd, Bool.false_eq_true] at h <;> simp only [val]
  · exact Real.sin_neg u
  · exact Real.sinh_neg u
  · exact Real.arctan_neg u
  · exact Real.arcsin_neg u
  · exact Real.arsinh_neg u
  · rw [← sub_eq_add_neg, sub_neg_eq_add, ← inv_div (1 + u), Real.log_inv, neg_div]

theorem val_neg_even {f : Fn} (h : f.isEven) (u : ℝ) : f.val (-u) = f.val u := by
  cases f <;> simp [isEven] at h <;> simp only [val]
  · exact Real.cos_neg u
  · exact Real.cosh_neg u

theorem Dom_neg {f : Fn} (h : f.isOdd ∨ f.isEven) {u : ℝ} (hu : f.Dom u) : f.Dom (-u) := by
  cases f <;> simp [isOdd, isEven] at h <;> simp_all [Dom]

end Fn

end AntiderivCheck
