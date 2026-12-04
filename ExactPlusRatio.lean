/-!
# Exact plus-exponent ratio 2 (core Lean 4.35.0, no Mathlib, no sorry)

From the Veech group of `square_tiled/cat_10_11.json` entry 5 in
HeywoodGeblomi/prym-direction-check @ 02f25dfa (10 squares, stratum H(6)).
Three Prym-preserving cusp parabolics:
  C0 width 3, direction (1,0), derivative [[1,3],[0,1]]
  C1 width 4, direction (0,1), derivative [[1,0],[-4,1]]
  C2 width 5, direction (1,-2), derivative [[11,5],[-20,-9]]
The element M = C0 C1 C2^{-1} has derivative [[159,88],[56,31]], trace 190.
Its plus block is (t^2 - 14t + 1)(t^2 + 4t + 1): absolute eigenvalues
(2+√3)^2 and 2+√3, so the plus-exponent ratio is exactly 2.
The minus block is (t^2 - 190t + 1)(t^2 + 1). No eigenvalue ±1, and 190
is a simple top absolute trace.
-/

abbrev IMat := List (List Int)
abbrev IPoly := List Int

def dot : List Int → List Int → Int
  | a :: as, b :: bs => a * b + dot as bs
  | _, _ => 0

def colHeads (m : IMat) : List Int := m.map fun row => row.headD 0
def colTails (m : IMat) : IMat := m.map fun row => row.tail

def transposeN : Nat → IMat → IMat
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, m =>
    if m.all (fun row => row == []) then []
    else colHeads m :: transposeN n (colTails m)

def mul (A B : IMat) : IMat :=
  let BT := transposeN (B.headD []).length B
  A.map fun row => BT.map (dot row)

def smulInt (c : Int) (m : IMat) : IMat :=
  m.map fun row => row.map fun x => c * x

-- characteristic polynomial det(tI − m), lowest degree first
def padd : IPoly → IPoly → IPoly
  | x :: xs, y :: ys => (x + y) :: padd xs ys
  | [], ys => ys
  | xs, [] => xs
def pscale (c : Int) (p : IPoly) : IPoly := p.map (c * ·)
def pmul : IPoly → IPoly → IPoly
  | [], _ => []
  | x :: xs, q => padd (pscale x q) (0 :: pmul xs q)
def pnorm (p : IPoly) : IPoly := ((p.reverse).dropWhile (· == 0)).reverse

def withIdxFrom {α : Type} : Nat → List α → List (α × Nat)
  | _, [] => []
  | k, x :: xs => (x, k) :: withIdxFrom (k + 1) xs
def removeAt {α : Type} : List α → Nat → List α
  | [], _ => []
  | _ :: xs, 0 => xs
  | x :: xs, k + 1 => x :: removeAt xs k
def charMat (m : IMat) : List (List IPoly) :=
  (withIdxFrom 0 m).map fun (row, i) =>
    (withIdxFrom 0 row).map fun (x, j) => if i = j then [-x, 1] else [-x]
def det : Nat → List (List IPoly) → IPoly
  | 0, _ => [1]
  | n + 1, m =>
    match m with
    | [] => [1]
    | row :: rest =>
      (withIdxFrom 0 row).foldl
        (fun acc (x, j) =>
          padd acc (pmul (if j % 2 = 0 then x else pscale (-1) x)
            (det n (rest.map (fun r => removeAt r j)))))
        []
def charpoly (m : IMat) : IPoly := pnorm (det m.length (charMat m))

def get2 (m : IMat) (i j : Nat) : Int := (m.getD i []).getD j 0
def det2 (m : IMat) : Int := get2 m 0 0 * get2 m 1 1 - get2 m 0 1 * get2 m 1 0
def tr2 (m : IMat) : Int := get2 m 0 0 + get2 m 1 1

def peval : IPoly → Int → Int
  | [], _ => 0
  | c :: cs, t => c + t * peval cs t

-- one horizontal multitwist (derivative [[1, sh], [0, 1]] with sh = 3)
-- Cusp parabolics and the pseudo-Anosov product M = C0 C1 C2^{-1}.
def C0 : IMat := [
  [1, 0, 0, 0, 1, 1, 0, 6],
  [0, 1, 0, 0, 1, 1, 6, 0],
  [0, 0, 1, 0, 0, 1, 0, 0],
  [0, 0, 0, 1, 1, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 1]
]
def C1 : IMat := [
  [1, 0, 0, 0, 0, 0, 0, 0],
  [-1, 0, -4, 0, 0, 1, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0],
  [-1, -1, 0, -4, 1, 1, 0, 0],
  [-1, -1, -4, 0, 0, 2, 0, 0],
  [0, -1, 0, 0, 0, 1, 1, 0],
  [-1, 0, 0, 0, 0, 0, 0, 1]
]
def C2 : IMat := [
  [5, 4, 4, 4, 2, -2, 4, 4],
  [-2, -1, -4, 0, 0, 0, -2, -2],
  [1, 1, 3, 0, 0, 0, 1, 1],
  [1, 1, 0, 3, 1, -1, 1, 1],
  [-6, -6, -4, -8, -3, 4, -6, -6],
  [-6, -6, -8, -4, -2, 3, -6, -6],
  [-2, -2, -2, -2, -1, 1, -1, -2],
  [-2, -2, -2, -2, -1, 1, -2, -1]
]
def C2inv : IMat := [
  [-3, -4, -4, -4, -2, 2, -4, -4],
  [2, 3, 4, 0, 0, 0, 2, 2],
  [-1, -1, -1, 0, 0, 0, -1, -1],
  [-1, -1, 0, -1, -1, 1, -1, -1],
  [6, 6, 4, 8, 5, -4, 6, 6],
  [6, 6, 8, 4, 2, -1, 6, 6],
  [2, 2, 2, 2, 1, -1, 3, 2],
  [2, 2, 2, 2, 1, -1, 2, 3]
]
def Dh : IMat := [[1, 3], [0, 1]]
def Dv : IMat := [[1, 0], [-4, 1]]
def D2 : IMat := [[11, 5], [-20, -9]]
def D2inv : IMat := [[-9, -5], [20, 11]]
def D : IMat := [[159, 88], [56, 31]]
def M : IMat := [
  [61, 66, 64, 64, 35, -31, 68, 74],
  [83, 78, 84, 76, 41, -30, 92, 86],
  [16, 16, 19, 12, 6, -4, 17, 17],
  [16, 16, 12, 19, 12, -10, 17, 17],
  [17, 17, 12, 20, 13, -11, 18, 18],
  [17, 17, 20, 12, 6, -4, 18, 18],
  [6, 5, 6, 6, 3, -2, 7, 6],
  [5, 6, 6, 6, 3, -3, 6, 7]
]
def Prym : IMat := [
  [0, -1, 0, 0, 0, 1, 0, 0],
  [-1, 0, 0, 0, -1, 0, 0, 0],
  [0, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -1, 0, 0],
  [0, 0, 0, 0, -1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, -1],
  [0, 0, 0, 0, 0, 0, -1, 0]
]
/-- Columns: minus trace 190, minus t^2+1, plus trace 14, plus trace -4. -/
def P : IMat := [
  [4, 0, -1, 0, 0, 0, -1, 0],
  [4, 3, -1, -2, 0, 1, 1, 0],
  [1, 0, 1, 0, -1, 0, 0, 0],
  [1, 0, 1, 0, 1, 0, 0, 0],
  [0, 3, 0, -2, 0, -1, 0, 0],
  [0, 3, 0, -2, 0, 1, 0, 0],
  [0, 1, 0, 1, 0, 0, 0, -1],
  [0, 1, 0, 1, 0, 0, 0, 1]
]
def Adj : IMat := [
  [-40, -40, -40, -40, 0, 40, 0, 0],
  [0, 0, 0, 0, -40, -40, -80, -80],
  [40, 40, -160, -160, 0, -40, 0, 0],
  [0, 0, 0, 0, 40, 40, -120, -120],
  [0, 0, 200, -200, 0, 0, 0, 0],
  [0, 0, 0, 0, 200, -200, 0, 0],
  [200, -200, 0, 0, 0, 200, 0, 0],
  [0, 0, 0, 0, 0, 0, 200, -200]
]
def I8 : IMat := [
  [1, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 1]
]
def Block14 : IMat := [[7, -6], [-8, 7]]
def BlockNeg4 : IMat := [[-5, -6], [1, 1]]
def Block0 : IMat := [[-1, -2], [1, 1]]
def Minus4 : IMat := [
  [159, 88, 0, 0],
  [56, 31, 0, 0],
  [0, 0, -1, -2],
  [0, 0, 1, 1]
]
def Plus4 : IMat := [
  [7, -6, 0, 0],
  [-8, 7, 0, 0],
  [0, 0, -5, -6],
  [0, 0, 1, 1]
]
def Block : IMat := [
  [159, 88, 0, 0, 0, 0, 0, 0],
  [56, 31, 0, 0, 0, 0, 0, 0],
  [0, 0, -1, -2, 0, 0, 0, 0],
  [0, 0, 1, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 7, -6, 0, 0],
  [0, 0, 0, 0, -8, 7, 0, 0],
  [0, 0, 0, 0, 0, 0, -5, -6],
  [0, 0, 0, 0, 0, 0, 1, 1]
]
def Sign : IMat := [
  [-1, 0, 0, 0, 0, 0, 0, 0],
  [0, -1, 0, 0, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 0, 0, 0],
  [0, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 1]
]
def Hol : IMat := [
  [1, 1, 1, 1, 0, -1, 0, 0],
  [0, 0, 0, 0, 1, 1, 2, 2]
]
def HolOnP : IMat := [
  [10, 0, 0, 0, 0, 0, 0, 0],
  [0, 10, 0, 0, 0, 0, 0, 0]
]

structure Zsqrt where
  a : Int
  b : Int
deriving DecidableEq, Repr

def zmul (d : Int) (x y : Zsqrt) : Zsqrt :=
  ⟨x.a * y.a + d * x.b * y.b, x.a * y.b + x.b * y.a⟩
def zadd (x y : Zsqrt) : Zsqrt := ⟨x.a + y.a, x.b + y.b⟩
def zneg (x : Zsqrt) : Zsqrt := ⟨-x.a, -x.b⟩
def zof (n : Int) : Zsqrt := ⟨n, 0⟩
def zzero : Zsqrt := ⟨0, 0⟩

def dotZ (d : Int) : List Int → List Zsqrt → Zsqrt
  | x :: xs, v :: vs => zadd (zmul d (zof x) v) (dotZ d xs vs)
  | _, _ => zzero

def mulVec (d : Int) (m : IMat) (v : List Zsqrt) : List Zsqrt :=
  m.map (dotZ d · v)

def smulZ (d : Int) (l : Zsqrt) (v : List Zsqrt) : List Zsqrt :=
  v.map (zmul d l)

def s : Zsqrt := ⟨2, 1⟩
def rUnit : Zsqrt := ⟨7, 4⟩
def v14 : List Zsqrt := [⟨-6, -4⟩, ⟨8, 4⟩]
def vNeg4 : List Zsqrt := [⟨-6, -8⟩, ⟨-1, 3⟩]

theorem word_product : mul C0 (mul C1 C2inv) = M := by decide
theorem cusp_inverse : mul C2 C2inv = I8 := by decide
theorem derivative_word : mul Dh (mul Dv D2inv) = D := by decide
theorem derivative_inverse : mul D2 D2inv = [[1, 0], [0, 1]] := by decide

theorem holonomy_generators :
    mul Hol C0 = mul Dh Hol ∧ mul Hol C1 = mul Dv Hol ∧ mul Hol C2 = mul D2 Hol := by decide

theorem holonomy_of_M : mul Hol M = mul D Hol := by decide

theorem pseudo_anosov_derivative : det2 D = 1 ∧ tr2 D = 190 ∧ (190 : Int) > 2 := by decide

theorem prym_involution : mul Prym Prym = I8 ∧ mul Prym M = mul M Prym := by decide

theorem prym_commutes_with_generators :
    mul Prym C0 = mul C0 Prym ∧ mul Prym C1 = mul C1 Prym ∧ mul Prym C2 = mul C2 Prym := by decide

theorem splitting : mul M P = mul P Block := by decide
theorem prym_on_basis : mul Prym P = mul P Sign := by decide
theorem tautological_plane : mul Hol P = HolOnP := by decide
theorem basis_invertible : mul P Adj = smulInt (-400) I8 := by decide

theorem block_charpolys :
    charpoly D = [1, -190, 1] ∧
    charpoly Block0 = [1, 0, 1] ∧
    charpoly Block14 = [1, -14, 1] ∧
    charpoly BlockNeg4 = [1, 4, 1] := by decide

theorem minus_factorization :
    charpoly Minus4 = [1, -190, 2, -190, 1] ∧
    charpoly Minus4 = pmul [1, -190, 1] [1, 0, 1] := by decide

theorem plus_factorization :
    charpoly Plus4 = [1, -10, -54, -10, 1] ∧
    charpoly Plus4 = pmul [1, -14, 1] [1, 4, 1] := by decide

/-- Absolute traces 14 and 4 satisfy the exact ratio-2 test b = a^2 - 2. -/
theorem exact_ratio_two : (14 : Int) = 4 * 4 - 2 := by decide

theorem block_dets :
    det2 D = 1 ∧ det2 Block0 = 1 ∧ det2 Block14 = 1 ∧ det2 BlockNeg4 = 1 := by decide

theorem no_eigenvalue_pm_one :
    peval [1, -190, 1] 1 ≠ 0 ∧ peval [1, -190, 1] (-1) ≠ 0 ∧
    peval [1, 0, 1] 1 ≠ 0 ∧ peval [1, 0, 1] (-1) ≠ 0 ∧
    peval [1, -14, 1] 1 ≠ 0 ∧ peval [1, -14, 1] (-1) ≠ 0 ∧
    peval [1, 4, 1] 1 ≠ 0 ∧ peval [1, 4, 1] (-1) ≠ 0 := by decide

theorem trace_dominance : (190 : Int) > 14 ∧ 14 > 4 ∧ 4 > 2 := by decide

theorem power_of_s :
    rUnit = zmul 3 s s ∧
    zadd (zadd (zmul 3 rUnit rUnit) (zneg (zmul 3 (zof 14) rUnit))) (zof 1) = zzero ∧
    zadd (zadd (zmul 3 s s) (zneg (zmul 3 (zof 4) s))) (zof 1) = zzero := by decide

theorem eigenpairs :
    mulVec 3 Block14 v14 = smulZ 3 rUnit v14 ∧
    mulVec 3 BlockNeg4 vNeg4 = smulZ 3 (zneg s) vNeg4 ∧
    v14 ≠ [zzero, zzero] ∧ vNeg4 ≠ [zzero, zzero] := by decide

/-!
## Geometric basis and intersection form

`scripts/verify_affine_homology.py` rebuilds these maps from the square gluings.
`MGeom`, `PGeom`, and `C0Geom`/`C1Geom`/`C2Geom` are the actions in that basis.
The columns of `QBasis` are the same basis written in the coordinates above, so
`stored * QBasis = QBasis * geometric`. `Intersect` is the algebraic intersection
form transported to the stored basis. It is skew and unimodular
(`Intersect * IntersectInv = I`), and `M`, the Prym involution, and the three
cusps preserve it.
-/

def MGeom : IMat := [
  [29, 96, 34, 96, 68, 17, 6, 17],
  [16, 51, 16, 44, 35, 6, 0, 12],
  [34, 96, 29, 96, 74, 17, -6, 17],
  [16, 44, 16, 51, 35, 12, 0, 6],
  [11, 34, 11, 34, 25, 6, 0, 6],
  [6, 12, 6, 20, 12, 7, 0, 0],
  [5, 17, 6, 17, 12, 3, 1, 3],
  [6, 20, 6, 12, 12, 0, 0, 7]
]
def PGeom : IMat := [
  [0, 0, -1, 0, 0, 0, 0, 0],
  [0, 0, 0, -1, 0, 0, 0, 0],
  [-1, 0, 0, 0, 0, 0, 0, 0],
  [0, -1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, -1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, -1],
  [0, 0, 0, 0, -1, 0, 1, 0],
  [0, 0, 0, 0, 0, -1, 0, 0]
]
def C0Geom : IMat := [
  [1, 0, 0, 0, 0, 0, 6, 0],
  [0, 1, 0, 0, 1, 0, 0, 1],
  [0, 0, 1, 0, 6, 0, -6, 0],
  [0, 0, 0, 1, 1, 1, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 1]
]
def C1Geom : IMat := [
  [1, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0],
  [-1, -2, -1, -2, 1, 0, 0, 0],
  [0, 0, 0, -4, 0, 1, 0, 0],
  [-1, -1, 0, -1, 0, 0, 1, 0],
  [0, -4, 0, 0, 0, 0, 0, 1]
]
def C2Geom : IMat := [
  [3, 6, 2, 6, 4, 1, 0, 1],
  [1, 5, 1, 2, 2, 0, 0, 1],
  [2, 6, 3, 6, 4, 1, 0, 1],
  [1, 2, 1, 5, 2, 1, 0, 0],
  [-4, -12, -4, -12, -7, -2, 0, -2],
  [-2, -4, -2, -8, -4, -1, 0, 0],
  [-2, -6, -2, -6, -4, -1, 1, -1],
  [-2, -8, -2, -4, -4, 0, 0, -1]
]
def QBasis : IMat := [
  [0, 1, 1, 1, 0, 0, 0, 0],
  [1, 1, 0, 1, 1, 0, 0, 1],
  [0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 1, 0, -1, 0]
]
/-- Algebraic intersection form in the stored basis. -/
def Intersect : IMat := [
  [0, 0, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 1, -1, -1],
  [0, 0, 0, 0, 1, 0, -1, -1],
  [0, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 0, -1, 0],
  [0, -1, 1, 1, 0, 1, 0, 0],
  [-1, 0, 1, 1, 0, 0, 0, 0]
]
def IntersectInv : IMat := [
  [0, -1, 0, 0, -1, -1, 0, -1],
  [1, 0, 1, 0, -1, -1, -1, 0],
  [0, -1, 0, 0, 0, -1, 0, 0],
  [0, 0, 0, 0, -1, 0, 0, 0],
  [1, 1, 0, 1, 0, 0, 0, 0],
  [1, 1, 1, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0]
]

theorem basis_change :
    mul M QBasis = mul QBasis MGeom ∧
    mul Prym QBasis = mul QBasis PGeom ∧
    mul C0 QBasis = mul QBasis C0Geom ∧
    mul C1 QBasis = mul QBasis C1Geom ∧
    mul C2 QBasis = mul QBasis C2Geom := by decide

theorem intersection_form :
    transposeN 8 Intersect = smulInt (-1) Intersect ∧
    mul Intersect IntersectInv = I8 ∧
    mul (transposeN 8 M) (mul Intersect M) = Intersect ∧
    mul (transposeN 8 Prym) (mul Intersect Prym) = Intersect ∧
    mul (transposeN 8 C0) (mul Intersect C0) = Intersect ∧
    mul (transposeN 8 C1) (mul Intersect C1) = Intersect ∧
    mul (transposeN 8 C2) (mul Intersect C2) = Intersect := by decide

#print axioms word_product
#print axioms cusp_inverse
#print axioms derivative_word
#print axioms derivative_inverse
#print axioms holonomy_generators
#print axioms holonomy_of_M
#print axioms pseudo_anosov_derivative
#print axioms prym_involution
#print axioms prym_commutes_with_generators
#print axioms splitting
#print axioms prym_on_basis
#print axioms tautological_plane
#print axioms basis_invertible
#print axioms block_charpolys
#print axioms minus_factorization
#print axioms plus_factorization
#print axioms exact_ratio_two
#print axioms block_dets
#print axioms no_eigenvalue_pm_one
#print axioms trace_dominance
#print axioms power_of_s
#print axioms eigenpairs
#print axioms basis_change
#print axioms intersection_form


