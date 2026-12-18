import Mathlib.Logic.Basic

namespace OMA.S_arxiv_2407_02734

/-- Quandle axioms on a carrier Q with right-action op and its inverse inv:
    (R1) idempotence, (R2) right invertibility, (R3) right self-distributivity. -/
def IsQuandle {Q : Type} (op inv : Q → Q → Q) : Prop :=
  (∀ x, op x x = x) ∧
  (∀ x y, inv (op x y) y = x) ∧
  (∀ x y, op (inv x y) y = x) ∧
  (∀ x y z, op (op x y) z = op (op x z) (op y z))

/-- Classical positive braid generators sigma_1, sigma_2 and their inverses on Q^3. -/
def sigma1 {Q : Type} (op : Q → Q → Q) (t : Q × Q × Q) : Q × Q × Q :=
  (op t.2.1 t.1, t.1, t.2.2)

def sigma1Inv {Q : Type} (inv : Q → Q → Q) (t : Q × Q × Q) : Q × Q × Q :=
  (t.2.1, inv t.1 t.2.1, t.2.2)

def sigma2 {Q : Type} (op : Q → Q → Q) (t : Q × Q × Q) : Q × Q × Q :=
  (t.1, op t.2.2 t.2.1, t.2.1)

def sigma2Inv {Q : Type} (inv : Q → Q → Q) (t : Q × Q × Q) : Q × Q × Q :=
  (t.1, t.2.2, inv t.2.1 t.2.2)

/-- Virtual crossing generators s_1, s_2 on Q^3. -/
def virt1 {Q : Type} (t : Q × Q × Q) : Q × Q × Q :=
  (t.2.1, t.1, t.2.2)

def virt2 {Q : Type} (t : Q × Q × Q) : Q × Q × Q :=
  (t.1, t.2.2, t.2.1)

/-- 3-element cyclic carrier for the dihedral (Fox 3-coloring) quandle R_3. -/
inductive Z3 : Type
  | z0 | z1 | z2
  deriving DecidableEq

/-- Dihedral quandle operation x |> y = 2y - x (mod 3). -/
def dihedral3 : Z3 → Z3 → Z3
  | .z0, .z0 => .z0 | .z0, .z1 => .z2 | .z0, .z2 => .z1
  | .z1, .z0 => .z2 | .z1, .z1 => .z1 | .z1, .z2 => .z0
  | .z2, .z0 => .z1 | .z2, .z1 => .z0 | .z2, .z2 => .z2

/-- Symmetric group S_3 = <r, s | r^3 = s^2 = 1, s r s = r^2>. -/
inductive S3 : Type
  | e | r | r2 | s | sr | sr2
  deriving DecidableEq

def mulS3 : S3 → S3 → S3
  | .e, y => y
  | x, .e => x
  | .r, .r => .r2   | .r, .r2 => .e   | .r, .s => .sr2  | .r, .sr => .s   | .r, .sr2 => .sr
  | .r2, .r => .e   | .r2, .r2 => .r  | .r2, .s => .sr  | .r2, .sr => .sr2 | .r2, .sr2 => .s
  | .s, .r => .sr   | .s, .r2 => .sr2 | .s, .s => .e    | .s, .sr => .r   | .s, .sr2 => .r2
  | .sr, .r => .sr2 | .sr, .r2 => .s  | .sr, .s => .r2  | .sr, .sr => .e  | .sr, .sr2 => .r
  | .sr2, .r => .s  | .sr2, .r2 => .sr | .sr2, .s => .r | .sr2, .sr => .r2 | .sr2, .sr2 => .e

def invS3 : S3 → S3
  | .e => .e | .r => .r2 | .r2 => .r | .s => .s | .sr => .sr | .sr2 => .sr2

/-- Conjugation quandle on S_3: x |> y = y x y^{-1} and its inverse y^{-1} x y. -/
def conjS3 (x y : S3) : S3 := mulS3 (mulS3 y x) (invS3 y)
def conjInvS3 (x y : S3) : S3 := mulS3 (mulS3 (invS3 y) x) y

/-- Total ordered Wirtinger monodromy product a * b * c in S_3. -/
def prod3 (t : S3 × S3 × S3) : S3 := mulS3 (mulS3 t.1 t.2.1) t.2.2

/-- Reidemeister algebra for welded links and solid ribbon torus links in R^4:
    (1) Complete welded / loop braid group WB_3 representation theorem: for any quandle
        (Q, op, inv), the induced actions sigma1, sigma2, virt1, virt2 on Q^3 satisfy
        all classical Reidemeister II and III moves, all virtual II and III moves,
        both mixed virtual III moves, and the welded Over-Commute (OC) move
        s_1 o sigma_2 o sigma_1 = sigma_2 o sigma_1 o s_2;
    (2) The dihedral quandle R_3 satisfies IsQuandle and strictly separates the forbidden
        Under-Commute (UC) move (sigma_1 o sigma_2 o s_1 != s_2 o sigma_1 o sigma_2);
    (3) The conjugation quandle of S_3 satisfies IsQuandle, preserves the total Wirtinger
        monodromy product prod3 under classical braid generators sigma1 and sigma2,
        and separates virtual/welded moves from classical braids via prod3. -/
theorem main :
    (∀ {Q : Type} (op inv : Q → Q → Q), IsQuandle op inv →
      (∀ t, sigma1Inv inv (sigma1 op t) = t) ∧
      (∀ t, sigma1 op (sigma1Inv inv t) = t) ∧
      (∀ t, sigma2Inv inv (sigma2 op t) = t) ∧
      (∀ t, sigma2 op (sigma2Inv inv t) = t) ∧
      (∀ t, sigma1 op (sigma2 op (sigma1 op t)) = sigma2 op (sigma1 op (sigma2 op t))) ∧
      (∀ t : Q × Q × Q, virt1 (virt1 t) = t) ∧
      (∀ t : Q × Q × Q, virt2 (virt2 t) = t) ∧
      (∀ t : Q × Q × Q, virt1 (virt2 (virt1 t)) = virt2 (virt1 (virt2 t))) ∧
      (∀ t, virt1 (virt2 (sigma1 op t)) = sigma2 op (virt1 (virt2 t))) ∧
      (∀ t, virt2 (virt1 (sigma2 op t)) = sigma1 op (virt2 (virt1 t))) ∧
      (∀ t, virt1 (sigma2 op (sigma1 op t)) = sigma2 op (sigma1 op (virt2 t)))) ∧
    (IsQuandle dihedral3 dihedral3 ∧
      sigma1 dihedral3 (sigma2 dihedral3 (virt1 (.z0, .z1, .z2))) ≠
      virt2 (sigma1 dihedral3 (sigma2 dihedral3 (.z0, .z1, .z2)))) ∧
    (IsQuandle conjS3 conjInvS3 ∧
      (∀ t, prod3 (sigma1 conjS3 t) = prod3 t) ∧
      (∀ t, prod3 (sigma2 conjS3 t) = prod3 t) ∧
      prod3 (virt1 (.r, .s, .e)) ≠ prod3 (.r, .s, .e)) := by
  sorry

end OMA.S_arxiv_2407_02734
