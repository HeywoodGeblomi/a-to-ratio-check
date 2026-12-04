/-!
# A → ratio check (standalone, core Lean 4.35.0, no Mathlib)

Matrices are the stored ones from `data/kz_along_A.json`
(HeywoodGeblomi/omega-ed6-h1plus-measure @ b7c4a7a):
  A      = [[31, 10], [65, 21]]          (2×2, the closed-geodesic generator)
  M_plus = [[-15, 0, -2, 0], [0, 1, 0, -3], [8, 0, 1, 0], [0, 2, 0, -5]]

Encoding as in a-to-ratio-lean/Statement.lean: a + b√3 is `⟨a, b⟩`;
polynomials are integer coefficient lists, lowest degree first.

Result certified below, for these stored matrices only:
  * M_plus eigenvalues are −r, −r⁻¹, −s, −s⁻¹ with r = 7+4√3, s = 2+√3, and r = s².
  * ρ(A) = 26+15√3 = s³.
  * Hence, as a calculation about this toy pair, log|eig|/log ρ(A) = (2/3, 1/3, −1/3, −2/3).
  * (1, 1/2, −1/2, −1) is the same spectrum normalized by the top growth of M_plus.
The log step is not formalized (core has no reals/logs); the algebraic inputs
r = s² and ρ = s³ are, and the log ratios follow from them.

This 2:1 ratio is not a theorem about a translation surface. M_plus is the
two-torus toy model; see RealPrymCheck.lean for a square-tiled Prym origami
whose plus-part ratio is not 2:1.
-/

structure Z3 where
  a : Int
  b : Int
deriving DecidableEq, Repr

namespace Z3
def mul (x y : Z3) : Z3 := ⟨x.a * y.a + 3 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def add (x y : Z3) : Z3 := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : Z3) : Z3 := ⟨-x.a, -x.b⟩
def ofInt (n : Int) : Z3 := ⟨n, 0⟩
def zero : Z3 := ⟨0, 0⟩
end Z3

abbrev IMat := List (List Int)
abbrev IPoly := List Int

def A : IMat := [[31, 10], [65, 21]]
def MPlus : IMat := [[-15, 0, -2, 0], [0, 1, 0, -3], [8, 0, 1, 0], [0, 2, 0, -5]]

-- polynomial arithmetic
def padd : IPoly → IPoly → IPoly
  | x :: xs, y :: ys => (x + y) :: padd xs ys
  | [], ys => ys
  | xs, [] => xs
def pscale (c : Int) (p : IPoly) : IPoly := p.map (c * ·)
def pmul : IPoly → IPoly → IPoly
  | [], _ => []
  | x :: xs, q => padd (pscale x q) (0 :: pmul xs q)
def pnorm (p : IPoly) : IPoly := ((p.reverse).dropWhile (· == 0)).reverse

-- characteristic polynomial det(tI − m) by first-row Laplace expansion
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
          padd acc (pmul (if j % 2 = 0 then x else pscale (-1) x) (det n (rest.map (fun r => removeAt r j)))))
        []
def charpoly (m : IMat) : IPoly := pnorm (det m.length (charMat m))

-- matrix–vector over Z[√3]
def dotZ : List Int → List Z3 → Z3
  | x :: xs, v :: vs => Z3.add (Z3.mul (Z3.ofInt x) v) (dotZ xs vs)
  | _, _ => Z3.zero
def mulVecZ (m : IMat) (v : List Z3) : List Z3 := m.map (fun row => dotZ row v)
def smulZ (l : Z3) (v : List Z3) : List Z3 := v.map (Z3.mul l)

def s : Z3 := ⟨2, 1⟩     -- 2 + √3
def r : Z3 := ⟨7, 4⟩     -- 7 + 4√3
def rho : Z3 := ⟨26, 15⟩ -- 26 + 15√3

-- eigenvectors of M_plus
def vR : List Z3 := [⟨1, 0⟩, ⟨0, 0⟩, ⟨-4, 2⟩, ⟨0, 0⟩]
def vS : List Z3 := [⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨3, 1⟩]

/-- Characteristic polynomials and their factorizations. -/
theorem charpolys :
    charpoly A = [1, -52, 1] ∧
    charpoly MPlus = [1, 18, 58, 18, 1] ∧
    charpoly MPlus = pmul [1, 14, 1] [1, 4, 1] := by decide

/-- The growth rates are powers of s: top M_plus rate r = s², dilatation ρ(A) = s³. -/
theorem power_relations :
    r = Z3.mul s s ∧
    rho = Z3.mul s (Z3.mul s s) := by decide

/-- Explicit eigenpairs: M_plus vR = −r vR, M_plus vS = −s vS (nonzero vectors). -/
theorem eigenpairs :
    mulVecZ MPlus vR = smulZ (Z3.neg r) vR ∧
    mulVecZ MPlus vS = smulZ (Z3.neg s) vS ∧
    vR ≠ [Z3.zero, Z3.zero, Z3.zero, Z3.zero] ∧
    vS ≠ [Z3.zero, Z3.zero, Z3.zero, Z3.zero] := by decide

/-- The two 2×2 blocks of M_plus: coordinates (c0, c2) and (c1, c3). -/
def Block1 : IMat := [[-15, -2], [8, 1]]
def Block2 : IMat := [[1, -3], [2, -5]]
/-- In basis order (c0, c2, c1, c3), M_plus = diag(Block1, Block2). -/
def MPlusReordered : IMat := [[-15, -2, 0, 0], [8, 1, 0, 0], [0, 0, 1, -3], [0, 0, 2, -5]]

theorem blocks :
    charpoly Block1 = [1, 14, 1] ∧ charpoly Block2 = [1, 4, 1] := by decide

theorem reordered_same_charpoly :
    charpoly MPlusReordered = charpoly MPlus := by decide

/-- 2×2 determinant. For a 2×2 matrix, det = 1 means it preserves J2 = [[0,1],[-1,0]],
    i.e. it is symplectic (in SL(2, Z)). -/
def get2 (m : IMat) (i j : Nat) : Int := (m.getD i []).getD j 0
def det2 (m : IMat) : Int := get2 m 0 0 * get2 m 1 1 - get2 m 0 1 * get2 m 1 0

theorem symplectic_dets : det2 A = 1 ∧ det2 Block1 = 1 ∧ det2 Block2 = 1 := by decide

#print axioms charpolys
#print axioms power_relations
#print axioms eigenpairs
#print axioms blocks
#print axioms reordered_same_charpoly
#print axioms symplectic_dets
