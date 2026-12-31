import AntiderivCheck.MQPoly

/-!
# Rioboo's algorithm over real multi-quadratic numbers

Unverified helper of the real-form stage (its output is accepted only through `checkWith`). `logToAtan A B`: polynomials `P₁, P₂, …` with `d/dx (i log ((A + iB) / (A - iB))) = d/dx ∑ 2 arctan Pⱼ`
  (Bronstein, Symbolic Integration I, §2.8). Hence `arg (A + iB) = - ∑ arctan Pⱼ` up to a constant.
-/

namespace AntiderivCheck.RealForm

/-- The arguments of Rioboo's arctangents. -/
def logToAtanAux : ℕ → UP → UP → List UP
  | 0, _, _ => []
  | n + 1, A, B =>
    if B = [] then [] else
      let qr := UP.divMod A B
      if qr.2 = [] then [qr.1]
      else if A.length < B.length then logToAtanAux n (UP.neg B) A
      else
        let r := UP.xgcd B (UP.neg A)       -- `r.1 B - r.2.1 A = r.2.2`
        let D := r.1; let C := r.2.1; let G := r.2.2
        (UP.divMod (UP.add (UP.mul A D) (UP.mul B C)) G).1 :: logToAtanAux n D C

def logToAtan (A B : UP) : List UP := logToAtanAux (2 * (A.length + B.length) + 4) (UP.trim A) (UP.trim B)

end AntiderivCheck.RealForm
