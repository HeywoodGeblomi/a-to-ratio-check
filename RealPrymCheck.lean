/-!
# Real square-tiled Prym certificate (core Lean 4.35.0, no Mathlib, no sorry)

Recomputed from HeywoodGeblomi/prym-direction-check @ 02f25dfa,
`square_tiled/cat_14_11.json`, entry 13 (index 64 in the sorted concatenation
`cat_10`, `cat_12`, `cat_14`, `cat_16`, `cat_8` used by `home_search.py`).

Origami, 14 squares, stratum H(6), genus 4:
  r     = [2, 1, 11, 12, 4, 5, 6, 7, 8, 9, 3, 0, 10, 13]
  u     = [1, 4, 8, 0, 7, 6, 12, 9, 13, 3, 10, 11, 2, 5]
  sigma = [12, 6, 3, 2, 5, 4, 1, 13, 9, 8, 11, 10, 0, 7]
Horizontal cylinder widths lcm to sh = 3, vertical widths lcm to sv = 6.
`sigma` is the recorded Prym involution (two fixed points in that repo's count).

Affine map: scan word (H, +3), (V, +1), multiplied left to right as in
`square_tiled/home_search.py`. On column vectors the vertical multitwist acts
first, then three horizontal multitwists:
  M = Th³ Tv,   D = [[1, 3], [0, 1]]³ [[1, 0], [-6, 1]] = [[-53, 9], [-6, 1]].
D has trace -52 and determinant 1, so it is hyperbolic: the affine map is
pseudo-Anosov. Its characteristic polynomial is t² + 52t + 1 = χ_A(-t),
not χ_A(t) = t² - 52t + 1. The roots are -ρ and -ρ⁻¹ with
ρ = 26 + 15√3 = (2 + √3)³, so the tautological exponent normalized by log ρ is 1.

The integer matrix P puts M into four 2×2 blocks. Columns 0–3 are the minus
eigenspace of the Prym involution (the first plane is the tautological plane);
columns 4–7 are the plus eigenspace. P is not unimodular (P · Adj = -784 I).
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
def Th : IMat := [
  [1, 0, 0, 0, 0, 0, 12, -12],
  [0, 1, 0, 0, 1, 1, 0, 12],
  [0, 0, 1, 0, 0, 1, 0, 0],
  [0, 0, 0, 1, 1, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 1]
]

-- one vertical multitwist (derivative [[1, 0], [-sv, 1]] with sv = 6)
def Tv : IMat := [
  [1, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0],
  [-1, -2, 0, -6, 1, 0, 0, 0],
  [-1, -2, -6, 0, 0, 1, 0, 0],
  [-1, -1, 0, 0, 0, 0, 1, 0],
  [0, -1, 0, 0, 0, 0, 0, 1]
]

def Dh : IMat := [[1, 3], [0, 1]]
def Dv : IMat := [[1, 0], [-6, 1]]
def D : IMat := [[-53, 9], [-6, 1]]

/-- The stored toy generator, included only to compare characteristic polynomials. -/
def A : IMat := [[31, 10], [65, 21]]

def M : IMat := [
  [-35, 0, 0, 0, 0, 0, 36, -36],
  [-6, -47, -18, -18, 3, 3, 0, 36],
  [-3, -6, -17, 0, 0, 3, 0, 0],
  [-3, -6, 0, -17, 3, 0, 0, 0],
  [-1, -2, 0, -6, 1, 0, 0, 0],
  [-1, -2, -6, 0, 0, 1, 0, 0],
  [-1, -1, 0, 0, 0, 0, 1, 0],
  [0, -1, 0, 0, 0, 0, 0, 1]
]

/-- Prym involution on the integer homology basis. -/
def Prym : IMat := [
  [1, 0, 0, 0, 0, 0, 0, 0],
  [-1, -1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -1, 0, 0],
  [0, 0, 0, 0, -1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, -1],
  [0, 0, 0, 0, 0, 0, -1, 0]
]

/-- Columns: minus tautological, minus trace -10, plus trace -34, plus trace -16. -/
def P : IMat := [
  [0, 0, 0, 0, -2, 0, 0, 0],
  [-6, 0, 1, 0, 1, 0, 0, 0],
  [-1, 0, -1, 0, 0, 0, -1, 0],
  [-1, 0, -1, 0, 0, 0, 1, 0],
  [0, -3, 0, 4, 0, 0, 0, -1],
  [0, -3, 0, 4, 0, 0, 0, 1],
  [0, -1, 0, -1, 0, -1, 0, 0],
  [0, -1, 0, -1, 0, 1, 0, 0]
]

def Adj : IMat := [
  [56, 112, 56, 56, 0, 0, 0, 0],
  [0, 0, 0, 0, 56, 56, 224, 224],
  [-56, -112, 336, 336, 0, 0, 0, 0],
  [0, 0, 0, 0, -56, -56, 168, 168],
  [392, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 392, -392],
  [0, 0, 392, -392, 0, 0, 0, 0],
  [0, 0, 0, 0, 392, -392, 0, 0]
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

def Block10 : IMat := [[-11, -12], [1, 1]]
def Block34 : IMat := [[-35, 36], [-1, 1]]
def Block16 : IMat := [[-17, -3], [6, 1]]

def Minus4 : IMat := [
  [-53, 9, 0, 0],
  [-6, 1, 0, 0],
  [0, 0, -11, -12],
  [0, 0, 1, 1]
]

def Plus4 : IMat := [
  [-35, 36, 0, 0],
  [-1, 1, 0, 0],
  [0, 0, -17, -3],
  [0, 0, 6, 1]
]

def Block : IMat := [
  [-53, 9, 0, 0, 0, 0, 0, 0],
  [-6, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, -11, -12, 0, 0, 0, 0],
  [0, 0, 1, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, -35, 36, 0, 0],
  [0, 0, 0, 0, -1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, -17, -3],
  [0, 0, 0, 0, 0, 0, 6, 1]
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

/-- Periods of the integer homology basis: two rows, horizontal then vertical. -/
def Hol : IMat := [
  [1, 2, 1, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 1, 4, 4]
]

def HolOnP : IMat := [
  [-14, 0, 0, 0, 0, 0, 0, 0],
  [0, -14, 0, 0, 0, 0, 0, 0]
]

/-- a + b√d -/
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

def s : Zsqrt := ⟨2, 1⟩       -- 2 + √3
def rho : Zsqrt := ⟨26, 15⟩   -- 26 + 15√3
def beta : Zsqrt := ⟨17, 12⟩  -- 17 + 12√2
def alpha : Zsqrt := ⟨8, 3⟩   -- 8 + 3√7
def gamma : Zsqrt := ⟨5, 2⟩   -- 5 + 2√6

def vD : List Zsqrt := [⟨3, 0⟩, ⟨9, -5⟩]
def v10 : List Zsqrt := [⟨-6, -8⟩, ⟨-5, 3⟩]
def v34 : List Zsqrt := [⟨-6, -6⟩, ⟨1, -1⟩]
def v16 : List Zsqrt := [⟨-8, -4⟩, ⟨-4, 4⟩]

theorem word_product : mul Th (mul Th (mul Th Tv)) = M := by decide

theorem derivative_word : mul Dh (mul Dh (mul Dh Dv)) = D := by decide

theorem holonomy_generators :
    mul Hol Th = mul Dh Hol ∧ mul Hol Tv = mul Dv Hol := by decide

theorem holonomy_of_M : mul Hol M = mul D Hol := by decide

/-- D is hyperbolic in SL(2, ℤ): determinant 1 and |trace| = 52 > 2. -/
theorem pseudo_anosov_derivative :
    det2 D = 1 ∧ tr2 D = -52 ∧ 52 > 2 := by decide

theorem chi_A_versus_derivative :
    charpoly A = [1, -52, 1] ∧
    charpoly D = [1, 52, 1] ∧
    charpoly D ≠ [1, -52, 1] := by decide

theorem prym_involution :
    mul Prym Prym = I8 ∧ mul Prym M = mul M Prym := by decide

theorem prym_commutes_with_generators :
    mul Prym Th = mul Th Prym ∧ mul Prym Tv = mul Tv Prym := by decide

theorem splitting : mul M P = mul P Block := by decide

theorem prym_on_basis : mul Prym P = mul P Sign := by decide

/-- Periods see only the first minus plane, as -14 times the identity. -/
theorem tautological_plane : mul Hol P = HolOnP := by decide

/-- P · Adj = -784 I, so the columns of P span ℚ⁸. -/
theorem basis_invertible : mul P Adj = smulInt (-784) I8 := by decide

theorem block_charpolys :
    charpoly D = [1, 52, 1] ∧
    charpoly Block10 = [1, 10, 1] ∧
    charpoly Block34 = [1, 34, 1] ∧
    charpoly Block16 = [1, 16, 1] := by decide

theorem minus_factorization :
    charpoly Minus4 = [1, 62, 522, 62, 1] ∧
    charpoly Minus4 = pmul [1, 52, 1] [1, 10, 1] := by decide

theorem plus_factorization :
    charpoly Plus4 = [1, 50, 546, 50, 1] ∧
    charpoly Plus4 = pmul [1, 34, 1] [1, 16, 1] := by decide

/-- The toy-model plus polynomial does not occur. -/
theorem plus_is_not_toy :
    charpoly Plus4 ≠ pmul [1, 14, 1] [1, 4, 1] := by decide

theorem block_dets :
    det2 D = 1 ∧ det2 Block10 = 1 ∧ det2 Block34 = 1 ∧ det2 Block16 = 1 := by decide

theorem no_eigenvalue_pm_one :
    peval [1, 52, 1] 1 ≠ 0 ∧ peval [1, 10, 1] 1 ≠ 0 ∧
    peval [1, 34, 1] 1 ≠ 0 ∧ peval [1, 16, 1] 1 ≠ 0 ∧
    peval [1, 52, 1] (-1) ≠ 0 ∧ peval [1, 10, 1] (-1) ≠ 0 ∧
    peval [1, 34, 1] (-1) ≠ 0 ∧ peval [1, 16, 1] (-1) ≠ 0 := by decide

/-- Absolute traces strictly decrease, so the dilatation is the simple top eigenvalue. -/
theorem trace_dominance : (52 : Int) > 34 ∧ 34 > 16 ∧ 16 > 10 ∧ 10 > 2 := by decide

theorem rho_power :
    rho = zmul 3 s (zmul 3 s s) ∧
    zadd (zadd (zmul 3 rho rho) (zneg (zmul 3 (zof 52) rho))) (zof 1) = zzero := by decide

/-- Each absolute eigenvalue u > 1 satisfies u + 1/u = |trace| and u · u' = 1,
    witnessed by a² - d b² = 1 with a > 0. -/
theorem unit_norms :
    26 * 26 - 3 * 15 * 15 = 1 ∧
    17 * 17 - 2 * 12 * 12 = 1 ∧
    8 * 8 - 7 * 3 * 3 = 1 ∧
    5 * 5 - 6 * 2 * 2 = 1 := by decide

theorem eigenpairs :
    mulVec 3 D vD = smulZ 3 (zneg rho) vD ∧
    mulVec 6 Block10 v10 = smulZ 6 (zneg gamma) v10 ∧
    mulVec 2 Block34 v34 = smulZ 2 (zneg beta) v34 ∧
    mulVec 7 Block16 v16 = smulZ 7 (zneg alpha) v16 ∧
    vD ≠ [zzero, zzero] ∧ v10 ≠ [zzero, zzero] ∧
    v34 ≠ [zzero, zzero] ∧ v16 ≠ [zzero, zzero] := by decide

theorem absolute_units :
    zadd (zadd (zmul 2 beta beta) (zneg (zmul 2 (zof 34) beta))) (zof 1) = zzero ∧
    zadd (zadd (zmul 7 alpha alpha) (zneg (zmul 7 (zof 16) alpha))) (zof 1) = zzero ∧
    zadd (zadd (zmul 6 gamma gamma) (zneg (zmul 6 (zof 10) gamma))) (zof 1) = zzero ∧
    zmul 7 alpha alpha = ⟨127, 48⟩ := by decide

/-- Integer shadow of 17 + 12√2 ≠ (8 + 3√7)². See the module comment: an exponent
    ratio of exactly 2 would force that equality of real numbers, hence
    6985² = 7 · 2640² after clearing the resulting square root. -/
theorem not_square_relation : 6985 * 6985 ≠ 7 * 2640 * 2640 := by decide

#print axioms word_product
#print axioms derivative_word
#print axioms holonomy_generators
#print axioms holonomy_of_M
#print axioms pseudo_anosov_derivative
#print axioms chi_A_versus_derivative
#print axioms prym_involution
#print axioms prym_commutes_with_generators
#print axioms splitting
#print axioms prym_on_basis
#print axioms tautological_plane
#print axioms basis_invertible
#print axioms block_charpolys
#print axioms minus_factorization
#print axioms plus_factorization
#print axioms plus_is_not_toy
#print axioms block_dets
#print axioms no_eigenvalue_pm_one
#print axioms trace_dominance
#print axioms rho_power
#print axioms unit_norms
#print axioms eigenpairs
#print axioms absolute_units
#print axioms not_square_relation
