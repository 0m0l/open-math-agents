import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H2_R1_H4_R1
import Mathlib

/-!
# Seventeen points in a normalized rectangular chart

Four times the squared radius in chart coordinates equals
(1+XY)(1+YZ)(1+ZX)/(XYZ) for squared abscissas X,Y,Z.
A balanced pair comparison fixes at most one squared apex.
For ten or more distinct values we use an ordered seven-index certificate.
For nine values, the two-completions bound for a fixed chord rules out
any tied completions from distinct classes. The proof then selects a
decreasing, mixed or increasing subsystem. Both finite decision trees are
ordinary Lean terms. The coloring theorem is from the ancestor reduction.
-/

namespace OrderedSeven
def Increasing (f : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ a b c d e g : ℕ, (a < b ∧ b < c ∧ c < 7 ∧ d < e ∧ e < g ∧ g < 7 ∧ 4 ≤ g ∧
    a ≤ d ∧ b ≤ e ∧ c ≤ g ∧ (a < d ∨ b < e ∨ c < g)) → f a b c < f d e g

def Labels (f : ℕ → ℕ → ℕ → ℝ) (a b c d e : ℕ) : List ℝ :=
  [f a b c, f a b d, f a b e, f a c d, f a c e, f a d e, f b c d, f b c e, f b d e, f c d e]

private theorem split5 {A B C D E : Prop} (s : A ∨ B ∨ C ∨ D ∨ E)
    (a : A → False) (b : B → False) (c : C → False) (d : D → False) (e : E → False) : False :=
  s.elim a fun h => h.elim b fun h => h.elim c fun h => h.elim d e

set_option maxHeartbeats 2000000 in
private theorem collisions (f : ℕ → ℕ → ℕ → ℝ) (mono : Increasing f)
    (no : ¬ ∃ a b c d e : ℕ, (a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < 7 ∧ 4 ≤ d) ∧ (Labels f a b c d e).Nodup)
    (a b c d e : ℕ) (h : a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < 7 ∧ 4 ≤ d) :
    f a b e = f a c d ∨ f a b e = f b c d ∨ f a c e = f b c d ∨ f a d e = f b c d ∨ f a d e = f b c e := by
  by_contra hn
  push Not at hn
  obtain ⟨g0,g1,g2,g3,g4⟩ := hn
  apply no
  refine ⟨a,b,c,d,e,h,?_⟩
  have n01 : f a b c ≠ f a b d := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n02 : f a b c ≠ f a b e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n03 : f a b c ≠ f a c d := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n04 : f a b c ≠ f a c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n05 : f a b c ≠ f a d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n06 : f a b c ≠ f b c d := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n07 : f a b c ≠ f b c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n08 : f a b c ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n09 : f a b c ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n12 : f a b d ≠ f a b e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n13 : f a b d ≠ f a c d := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n14 : f a b d ≠ f a c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n15 : f a b d ≠ f a d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n16 : f a b d ≠ f b c d := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n17 : f a b d ≠ f b c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n18 : f a b d ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n19 : f a b d ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n24 : f a b e ≠ f a c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n25 : f a b e ≠ f a d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n27 : f a b e ≠ f b c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n28 : f a b e ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n29 : f a b e ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n34 : f a c d ≠ f a c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n35 : f a c d ≠ f a d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n36 : f a c d ≠ f b c d := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n37 : f a c d ≠ f b c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n38 : f a c d ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n39 : f a c d ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n45 : f a c e ≠ f a d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n47 : f a c e ≠ f b c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n48 : f a c e ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n49 : f a c e ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n58 : f a d e ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n59 : f a d e ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n67 : f b c d ≠ f b c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n68 : f b c d ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n69 : f b c d ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n78 : f b c e ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n79 : f b c e ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n89 : f b d e ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  simp only [Labels, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true,
    not_or, List.nodup_nil, and_true]
  repeat' first | constructor | assumption

noncomputable def placed (f : ℕ → ℕ → ℕ → ℝ) (i j a : ℕ) : ℝ :=
  if a < i then f a i j else if a < j then f i a j else f i j a

def Unique (f : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ i j k l a b : ℕ, (i < j ∧ j < k ∧ k < l ∧ l < 7 ∧ a < 7 ∧ b < 7 ∧ a ≠ b) →
    placed f i l a = placed f j k a → placed f i l b = placed f j k b → False

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem seven (f : ℕ → ℕ → ℕ → ℝ) (mono : Increasing f) (unq : Unique f) :
    ∃ a b c d e : ℕ, (a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < 7 ∧ 4 ≤ d) ∧ (Labels f a b c d e).Nodup := by
  by_contra no
  have c01245 := collisions f mono no 0 1 2 4 5 (by decide)
  have c01246 := collisions f mono no 0 1 2 4 6 (by decide)
  have c01256 := collisions f mono no 0 1 2 5 6 (by decide)
  have c01345 := collisions f mono no 0 1 3 4 5 (by decide)
  have c01346 := collisions f mono no 0 1 3 4 6 (by decide)
  have c01356 := collisions f mono no 0 1 3 5 6 (by decide)
  have c01456 := collisions f mono no 0 1 4 5 6 (by decide)
  have c02345 := collisions f mono no 0 2 3 4 5 (by decide)
  have c02346 := collisions f mono no 0 2 3 4 6 (by decide)
  have c02356 := collisions f mono no 0 2 3 5 6 (by decide)
  have c02456 := collisions f mono no 0 2 4 5 6 (by decide)
  have c03456 := collisions f mono no 0 3 4 5 6 (by decide)
  have c12345 := collisions f mono no 1 2 3 4 5 (by decide)
  have c12346 := collisions f mono no 1 2 3 4 6 (by decide)
  have c12356 := collisions f mono no 1 2 3 5 6 (by decide)
  have c12456 := collisions f mono no 1 2 4 5 6 (by decide)
  have c13456 := collisions f mono no 1 3 4 5 6 (by decide)
  have c23456 := collisions f mono no 2 3 4 5 6 (by decide)
  have h016_026 := mono 0 1 6 0 2 6 (by decide)
  have h035_135 := mono 0 3 5 1 3 5 (by decide)
  have h035_045 := mono 0 3 5 0 4 5 (by decide)
  have h035_145 := mono 0 3 5 1 4 5 (by decide)
  have h035_245 := mono 0 3 5 2 4 5 (by decide)
  have h046_056 := mono 0 4 6 0 5 6 (by decide)
  have h145_245 := mono 1 4 5 2 4 5 (by decide)
  have h145_246 := mono 1 4 5 2 4 6 (by decide)
  have h134_235 := mono 1 3 4 2 3 5 (by decide)
  have h234_235 := mono 2 3 4 2 3 5 (by decide)
  have h126_136 := mono 1 2 6 1 3 6 (by decide)
  have h126_146 := mono 1 2 6 1 4 6 (by decide)
  have h034_035 := mono 0 3 4 0 3 5 (by decide)
  have h024_025 := mono 0 2 4 0 2 5 (by decide)
  have h124_234 := mono 1 2 4 2 3 4 (by decide)
  have h124_245 := mono 1 2 4 2 4 5 (by decide)
  have h235_245 := mono 2 3 5 2 4 5 (by decide)
  have h135_345 := mono 1 3 5 3 4 5 (by decide)
  have h245_345 := mono 2 4 5 3 4 5 (by decide)
  have h146_346 := mono 1 4 6 3 4 6 (by decide)
  have h015_026 := mono 0 1 5 0 2 6 (by decide)
  have h025_026 := mono 0 2 5 0 2 6 (by decide)
  have h125_135 := mono 1 2 5 1 3 5 (by decide)
  have h234_245 := mono 2 3 4 2 4 5 (by decide)
  have h046_146 := mono 0 4 6 1 4 6 (by decide)
  have h046_156 := mono 0 4 6 1 5 6 (by decide)
  have h134_234 := mono 1 3 4 2 3 4 (by decide)
  have h026_126 := mono 0 2 6 1 2 6 (by decide)
  have h026_136 := mono 0 2 6 1 3 6 (by decide)
  have h026_146 := mono 0 2 6 1 4 6 (by decide)
  have h146_156 := mono 1 4 6 1 5 6 (by decide)
  have h134_145 := mono 1 3 4 1 4 5 (by decide)
  have h134_245 := mono 1 3 4 2 4 5 (by decide)
  have h236_246 := mono 2 3 6 2 4 6 (by decide)
  have h036_136 := mono 0 3 6 1 3 6 (by decide)
  have h036_146 := mono 0 3 6 1 4 6 (by decide)
  have h146_246 := mono 1 4 6 2 4 6 (by decide)
  have h024_125 := mono 0 2 4 1 2 5 (by decide)
  have h124_125 := mono 1 2 4 1 2 5 (by decide)
  have h016_046 := mono 0 1 6 0 4 6 (by decide)
  have h025_125 := mono 0 2 5 1 2 5 (by decide)
  have h134_135 := mono 1 3 4 1 3 5 (by decide)
  have h025_046 := mono 0 2 5 0 4 6 (by decide)
  have h035_046 := mono 0 3 5 0 4 6 (by decide)
  have h045_046 := mono 0 4 5 0 4 6 (by decide)
  have h135_235 := mono 1 3 5 2 3 5 (by decide)
  have h126_236 := mono 1 2 6 2 3 6 (by decide)
  have h124_135 := mono 1 2 4 1 3 5 (by decide)
  have h016_036 := mono 0 1 6 0 3 6 (by decide)
  have h125_146 := mono 1 2 5 1 4 6 (by decide)
  have h135_145 := mono 1 3 5 1 4 5 (by decide)
  have h135_146 := mono 1 3 5 1 4 6 (by decide)
  have h015_016 := mono 0 1 5 0 1 6 (by decide)
  have h034_134 := mono 0 3 4 1 3 4 (by decide)
  have h026_036 := mono 0 2 6 0 3 6 (by decide)
  have h235_236 := mono 2 3 5 2 3 6 (by decide)
  have h136_146 := mono 1 3 6 1 4 6 (by decide)
  have h056_156 := mono 0 5 6 1 5 6 (by decide)
  have h246_346 := mono 2 4 6 3 4 6 (by decide)
  have h136_236 := mono 1 3 6 2 3 6 (by decide)
  have h036_046 := mono 0 3 6 0 4 6 (by decide)
  have h145_345 := mono 1 4 5 3 4 5 (by decide)
  have h136_346 := mono 1 3 6 3 4 6 (by decide)
  have h136_246 := mono 1 3 6 2 4 6 (by decide)
  have h034_235 := mono 0 3 4 2 3 5 (by decide)
  have h026_046 := mono 0 2 6 0 4 6 (by decide)
  have h025_035 := mono 0 2 5 0 3 5 (by decide)
  have h024_035 := mono 0 2 4 0 3 5 (by decide)
  have h124_134 := mono 1 2 4 1 3 4 (by decide)
  have h024_034 := mono 0 2 4 0 3 4 (by decide)
  have h024_134 := mono 0 2 4 1 3 4 (by decide)
  have h125_235 := mono 1 2 5 2 3 5 (by decide)
  have h036_056 := mono 0 3 6 0 5 6 (by decide)
  have h036_156 := mono 0 3 6 1 5 6 (by decide)
  have h134_236 := mono 1 3 4 2 3 6 (by decide)
  have h124_236 := mono 1 2 4 2 3 6 (by decide)
  have h025_135 := mono 0 2 5 1 3 5 (by decide)
  have h016_056 := mono 0 1 6 0 5 6 (by decide)
  have h024_135 := mono 0 2 4 1 3 5 (by decide)
  have h235_345 := mono 2 3 5 3 4 5 (by decide)
  have h034_045 := mono 0 3 4 0 4 5 (by decide)
  have h034_145 := mono 0 3 4 1 4 5 (by decide)
  have h045_245 := mono 0 4 5 2 4 5 (by decide)
  have h235_246 := mono 2 3 5 2 4 6 (by decide)
  have h235_346 := mono 2 3 5 3 4 6 (by decide)
  have h135_245 := mono 1 3 5 2 4 5 (by decide)
  have h236_346 := mono 2 3 6 3 4 6 (by decide)
  have h025_045 := mono 0 2 5 0 4 5 (by decide)
  have h125_245 := mono 1 2 5 2 4 5 (by decide)
  have h234_345 := mono 2 3 4 3 4 5 (by decide)
  have h015_025 := mono 0 1 5 0 2 5 (by decide)
  have h125_236 := mono 1 2 5 2 3 6 (by decide)
  have h025_145 := mono 0 2 5 1 4 5 (by decide)
  have h026_156 := mono 0 2 6 1 5 6 (by decide)
  have h124_235 := mono 1 2 4 2 3 5 (by decide)
  have h015_046 := mono 0 1 5 0 4 6 (by decide)
  have h046_246 := mono 0 4 6 2 4 6 (by decide)
  have h046_256 := mono 0 4 6 2 5 6 (by decide)
  have h045_145 := mono 0 4 5 1 4 5 (by decide)
  have h025_126 := mono 0 2 5 1 2 6 (by decide)
  have h135_236 := mono 1 3 5 2 3 6 (by decide)
  exact (split5 c02356
    (fun e0 => (split5 c01356
      (fun e => (ne_of_lt (LT.lt.trans_eq h016_026 e0) e))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_026 e0) h035_135) e))
      (fun e1 => (split5 c01456
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_026 e0) h035_045) e))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_026 e0) h035_145) e))
        (fun e => (unq 0 1 5 6 3 4 (by decide) e1 e))
        (fun e2 => (split5 c02456
          (fun e => (ne_of_lt (Eq.trans_lt e0 h035_045) e))
          (fun e => (ne_of_lt (Eq.trans_lt e0 h035_245) e))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e2) h145_245) e))
          (fun e => (ne_of_lt (Eq.trans_lt e2 h145_245) e))
          (fun e => (ne_of_lt (Eq.trans_lt e2 h145_246) e))))
        (fun e2 => (split5 c01256
          (fun e3 => (split5 c02456
            (fun e => (ne_of_lt (Eq.trans_lt e0 h035_045) e))
            (fun e => (ne_of_lt (Eq.trans_lt e0 h035_245) e))
            (fun e4 => (split5 c12356
              (fun e => (unq 2 3 5 6 0 1 (by decide) e0 e))
              (fun e5 => (split5 c12346
                (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e5)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans_eq h234_235 (Eq.symm e5)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e5)) h126_136) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e5)) h126_146) (Eq.symm e)))
                (fun e6 => (split5 c02346
                  (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e0)) (Eq.symm e)))
                  (fun e7 => (split5 c03456
                    (fun e8 => (split5 c01246
                      (fun e => (ne_of_lt (LT.lt.trans_eq h024_025 (Eq.symm e3)) (Eq.symm e)))
                      (fun e9 => (unq 0 1 4 5 2 6 (by decide) (Eq.trans (Eq.symm e3) e9) e2))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h124_234 (Eq.symm e7)) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h124_245 (Eq.symm e4)) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e5 h235_245) (Eq.symm e4)) (Eq.symm e)))))
                    (fun e => (ne_of_lt (Eq.trans_lt e1 h135_345) e))
                    (fun e => (ne_of_lt (Eq.trans_lt e4 h245_345) e))
                    (fun e => (unq 0 3 4 6 2 5 (by decide) e7 e))
                    (fun e => (ne_of_lt (Eq.trans_lt e2 h146_346) e))))
                  (fun e7 => (split5 c01246
                    (fun e => (ne_of_lt (LT.lt.trans_eq h024_025 (Eq.symm e3)) (Eq.symm e)))
                    (fun e => (unq 0 2 4 6 1 3 (by decide) e e7))
                    (fun e8 => (split5 c01245
                      (fun e9 => (unq 1 2 4 5 0 3 (by decide) e9 (Eq.trans (Eq.symm e1) e7)))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h015_026 e8) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h025_026 e8) e))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e8) e0) h035_045) (Eq.symm e)))
                      (fun e9 => (split5 c03456
                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e9 h125_135) (Eq.symm e1)) (Eq.symm e)))
                        (fun e => (ne_of_lt (Eq.trans_lt e1 h135_345) e))
                        (fun e => (ne_of_lt (Eq.trans_lt e4 h245_345) e))
                        (fun e10 => (unq 1 3 5 6 2 4 (by decide) e5 (Eq.trans (Eq.symm e2) e10)))
                        (fun e => (ne_of_lt (Eq.trans_lt e2 h146_346) e))))))
                    (fun e => (ne_of_lt (LT.lt.trans_eq h124_245 (Eq.symm e4)) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e5 h235_245) (Eq.symm e4)) (Eq.symm e)))))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h234_245 (Eq.symm e4)) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h046_146 e6) e))))))
              (fun e => (unq 1 2 5 6 0 3 (by decide) e3 e))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h235_245 (Eq.symm e4)) h046_156) (Eq.symm e)))
              (fun e5 => (split5 c02346
                (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e0)) (Eq.symm e)))
                (fun e6 => (split5 c12346
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e6)) h026_126) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e6) h026_126) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e6) h026_136) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e6) h026_146) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h146_156 e5) e))))
                (fun e6 => (split5 c12346
                  (fun e7 => (split5 c12456
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h134_145) e))
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h134_245) e))
                    (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e4) h046_146) (Eq.symm e)))
                    (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e4) h046_156) (Eq.symm e)))
                    (fun e => (ne_of_lt (Eq.trans_lt e5 h236_246) e))))
                  (fun e7 => (unq 2 3 5 6 0 1 (by decide) e0 (Eq.trans (Eq.trans e7 (Eq.symm e6)) e1)))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e6) h036_136) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e6) h036_146) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h146_156 e5) e))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h234_245 (Eq.symm e4)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans_eq h046_156 e5) e))))))
            (fun e4 => (unq 1 2 5 6 0 4 (by decide) e3 (Eq.trans (Eq.symm e2) e4)))
            (fun e => (ne_of_lt (Eq.trans_lt e2 h146_246) e))))
          (fun e3 => (split5 c02456
            (fun e => (ne_of_lt (Eq.trans_lt e0 h035_045) e))
            (fun e => (ne_of_lt (Eq.trans_lt e0 h035_245) e))
            (fun e => (unq 0 2 5 6 1 4 (by decide) e3 e))
            (fun e4 => (split5 c03456
              (fun e5 => (split5 c01246
                (fun e => (ne_of_lt (LT.lt.trans_eq h024_125 (Eq.symm e3)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans_eq h124_125 (Eq.symm e3)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e3)) h016_026) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e3)) h016_046) (Eq.symm e)))
                (fun e6 => (split5 c01245
                  (fun e7 => (split5 c02346
                    (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e0)) (Eq.symm e)))
                    (fun e8 => (split5 c12346
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e8)) h026_126) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h026_126) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h026_136) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h026_146) (Eq.symm e)))
                      (fun e9 => (unq 3 4 5 6 0 2 (by decide) e5 (Eq.trans (Eq.trans (Eq.symm e9) (Eq.symm e2)) e4)))))
                    (fun e => (unq 0 2 4 6 3 5 (by decide) e e4))
                    (fun e8 => (split5 c02345
                      (fun e9 => (split5 c01346
                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e9) h025_125) (Eq.symm e3)) (Eq.symm e)))
                        (fun e10 => (unq 2 3 4 5 0 1 (by decide) e9 (Eq.trans (Eq.symm e3) e10)))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h134_135 (Eq.symm e1)) (Eq.symm e)))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h134_234 (Eq.symm e8)) (Eq.symm e)))
                        (fun e => (ne_of_lt (Eq.trans_lt e6 h126_136) e))))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h025_046 e8) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h035_046 e8) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h045_046 e8) e))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e5) e1) h135_235) e))))
                    (fun e => (ne_of_lt (Eq.trans_lt e6 h126_236) e))))
                  (fun e7 => (split5 c02346
                    (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e0)) (Eq.symm e)))
                    (fun e8 => (unq 0 2 4 5 1 3 (by decide) e7 (Eq.trans (Eq.symm e0) e8)))
                    (fun e => (unq 0 2 4 6 3 5 (by decide) e e4))
                    (fun e8 => (split5 c02345
                      (fun e9 => (split5 c01346
                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e9) h025_125) (Eq.symm e3)) (Eq.symm e)))
                        (fun e10 => (unq 2 3 4 5 0 1 (by decide) e9 (Eq.trans (Eq.symm e3) e10)))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h134_135 (Eq.symm e1)) (Eq.symm e)))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h134_234 (Eq.symm e8)) (Eq.symm e)))
                        (fun e => (ne_of_lt (Eq.trans_lt e6 h126_136) e))))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h025_046 e8) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h035_046 e8) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h045_046 e8) e))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e5) e1) h135_235) e))))
                    (fun e => (ne_of_lt (Eq.trans_lt e6 h126_236) e))))
                  (fun e => (unq 0 1 4 5 2 6 (by decide) e e2))
                  (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h124_135 (Eq.symm e1)) e5) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e3) h016_036) e5) (Eq.symm e)))))))
              (fun e => (ne_of_lt (Eq.trans_lt e1 h135_345) e))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e4) h245_345) e))
              (fun e => (ne_of_lt (Eq.trans_lt e4 h245_345) e))
              (fun e => (ne_of_lt (Eq.trans_lt e2 h146_346) e))))
            (fun e => (ne_of_lt (Eq.trans_lt e2 h146_246) e))))
          (fun e => (unq 0 1 5 6 2 3 (by decide) e e1))
          (fun e => (ne_of_lt (LT.lt.trans_eq h125_146 (Eq.symm e2)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans_eq h126_146 (Eq.symm e2)) (Eq.symm e)))))))
      (fun e1 => (split5 c01456
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_026 e0) h035_045) e))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_026 e0) h035_145) e))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e1) h135_145) e))
        (fun e => (ne_of_lt (Eq.trans_lt e1 h135_145) e))
        (fun e => (ne_of_lt (Eq.trans_lt e1 h135_146) e))))
      (fun e1 => (split5 c01456
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_026 e0) h035_045) e))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_026 e0) h035_145) e))
        (fun e2 => (split5 c02456
          (fun e => (ne_of_lt (Eq.trans_lt e0 h035_045) e))
          (fun e => (ne_of_lt (Eq.trans_lt e0 h035_245) e))
          (fun e => (ne_of_lt (Eq.trans_lt e2 h145_245) e))
          (fun e3 => (split5 c03456
            (fun e4 => (split5 c02346
              (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e0)) (Eq.symm e)))
              (fun e5 => (split5 c12346
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e5)) h026_126) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e5) h026_126) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e5) h026_136) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e5) h026_146) (Eq.symm e)))
                (fun e6 => (split5 c12356
                  (fun e => (unq 2 3 5 6 0 1 (by decide) e0 e))
                  (fun e7 => (split5 c01346
                    (fun e8 => (split5 c01345
                      (fun e => (ne_of_lt (LT.lt.trans_eq h015_016 e8) e))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h015_016 e8) h034_134) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h134_234 (Eq.symm e5)) e0) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h134_234 (Eq.symm e5)) e0) h035_045) (Eq.symm e)))
                      (fun e9 => (unq 0 1 5 6 3 4 (by decide) (Eq.trans e4 e9) e2))))
                    (fun e => (unq 0 3 4 6 1 2 (by decide) e e5))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e5)) h026_036) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans_eq h134_145 (Eq.symm e2)) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans_eq h046_056 e1) e))))
                  (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h235_245 (Eq.symm e3)) e1) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h235_236 (Eq.symm e6)) h146_156) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e6) h146_156) (Eq.symm e)))))))
              (fun e => (unq 0 2 4 6 3 5 (by decide) e e3))
              (fun e5 => (split5 c02345
                (fun e6 => (split5 c12356
                  (fun e => (unq 2 3 5 6 0 1 (by decide) e0 e))
                  (fun e7 => (split5 c12346
                    (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e7)) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans_eq h234_235 (Eq.symm e7)) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e5) h046_056) e1) (Eq.symm e)))
                    (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e5) h046_146) (Eq.symm e)))
                    (fun e8 => (split5 c12456
                      (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.trans (Eq.symm e2) e5) h234_235) (Eq.symm e7)) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt e7 h235_245) e))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e3) e1) h136_146) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e3) h056_156) (Eq.symm e)))
                      (fun e9 => (split5 c13456
                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e2) h046_056) e1) (Eq.symm e)))
                        (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e1) e3) h245_345) e))
                        (fun e => (unq 1 3 5 6 2 4 (by decide) e7 e))
                        (fun e10 => (unq 2 3 5 6 0 4 (by decide) e0 (Eq.trans (Eq.symm e9) e10)))
                        (fun e => (ne_of_lt (Eq.trans_lt e9 h246_346) e))))))))
                  (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h235_245 (Eq.symm e3)) e1) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h235_245 (Eq.symm e3)) h056_156) (Eq.symm e)))
                  (fun e7 => (unq 1 2 3 5 4 6 (by decide) (Eq.trans (Eq.symm e2) e5) e7))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h025_046 e5) e))
                (fun e => (ne_of_lt (LT.lt.trans_eq h035_046 e5) e))
                (fun e => (ne_of_lt (LT.lt.trans_eq h045_046 e5) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h045_046 e5) h234_235) e))))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e1) h136_236) e))))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_046 e2) h145_345) e))
            (fun e => (ne_of_lt (Eq.trans_lt e2 h145_345) e))
            (fun e => (ne_of_lt (Eq.trans_lt e3 h245_345) e))
            (fun e => (ne_of_lt (Eq.trans_lt e1 h136_346) e))))
          (fun e => (ne_of_lt (Eq.trans_lt e1 h136_246) e))))
        (fun e2 => (split5 c02456
          (fun e => (ne_of_lt (Eq.trans_lt e0 h035_045) e))
          (fun e => (ne_of_lt (Eq.trans_lt e0 h035_245) e))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e2) h145_245) e))
          (fun e => (ne_of_lt (Eq.trans_lt e2 h145_245) e))
          (fun e => (ne_of_lt (Eq.trans_lt e1 h136_246) e))))
        (fun e => (ne_of_lt (Eq.trans_lt e1 h136_146) e))))))
    (fun e0 => (split5 c12346
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_235 (Eq.symm e0)) h026_126) (Eq.symm e)))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h026_126) (Eq.symm e)))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h026_136) (Eq.symm e)))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h026_146) (Eq.symm e)))
      (fun e1 => (split5 c02346
        (fun e => (ne_of_lt (LT.lt.trans_eq h034_235 (Eq.symm e0)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans_eq h234_235 (Eq.symm e0)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h026_036) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h026_046) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans_eq h046_146 e1) e))))))
    (fun e0 => (split5 c01356
      (fun e1 => (split5 c02346
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h034_035 (Eq.symm e1)) h016_026) (Eq.symm e)))
        (fun e2 => (split5 c12346
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e2)) h026_126) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e2) h026_126) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e2) h026_136) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e2) h026_146) (Eq.symm e)))
          (fun e3 => (split5 c12356
            (fun e4 => (split5 c01256
              (fun e => (ne_of_lt (LT.lt.trans_eq h025_035 (Eq.symm e1)) (Eq.symm e)))
              (fun e => (unq 0 2 5 6 1 3 (by decide) e e0))
              (fun e5 => (split5 c01246
                (fun e => (ne_of_lt (LT.lt.trans_eq h024_035 (Eq.symm e1)) (Eq.symm e)))
                (fun e6 => (split5 c01346
                  (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e1)) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt e6 h124_134) e))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e0)) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e2)) h026_046) (Eq.symm e)))
                  (fun e7 => (split5 c01245
                    (fun e8 => (split5 c01345
                      (fun e => (ne_of_lt (Eq.trans_lt e8 h024_034) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e8 h024_134) e))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e1) e6) h124_134) e))
                      (fun e9 => (split5 c02456
                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e9 h134_234) (Eq.symm e2)) (Eq.symm e)))
                        (fun e => (ne_of_lt (Eq.trans_lt e2 h234_245) e))
                        (fun e => (unq 0 2 5 6 3 4 (by decide) e0 e))
                        (fun e => (unq 0 2 4 6 1 5 (by decide) e6 e))
                        (fun e10 => (split5 c01456
                          (fun e => (ne_of_lt (Eq.trans_lt e1 h035_045) e))
                          (fun e => (ne_of_lt (Eq.trans_lt e1 h035_145) e))
                          (fun e => (unq 0 1 5 6 2 4 (by decide) e5 e))
                          (fun e => (ne_of_lt (LT.lt.trans_eq h145_246 (Eq.symm e10)) (Eq.symm e)))
                          (fun e => (ne_of_lt (LT.lt.trans_eq h146_246 (Eq.symm e10)) (Eq.symm e)))))))
                      (fun e => (unq 0 1 3 4 5 6 (by decide) e e7))))
                    (fun e => (ne_of_lt (LT.lt.trans_eq h015_016 e6) e))
                    (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h025_035 (Eq.symm e1)) e6) e))
                    (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e6) e1) h035_045) (Eq.symm e)))
                    (fun e8 => (split5 c01345
                      (fun e9 => (unq 1 3 4 5 0 2 (by decide) e9 (Eq.trans (Eq.symm e5) e2)))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h015_016 e6) h124_134) e))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e1) e6) h124_134) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq (LT.lt.trans_eq h134_234 (Eq.symm e2)) e5) (Eq.symm e8)) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt e8 h125_135) e))))))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h124_125 (Eq.symm e5)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e5)) h026_046) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e4 h135_235) (Eq.symm e0)) h036_046) (Eq.symm e)))))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h125_235 (Eq.symm e0)) h036_056) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e4 h135_235) (Eq.symm e0)) h036_056) (Eq.symm e)))))
            (fun e => (unq 1 3 5 6 0 2 (by decide) e1 e))
            (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h036_136) (Eq.symm e)))
            (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h036_156) (Eq.symm e)))
            (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e3) h146_156) (Eq.symm e)))))))
        (fun e => (ne_of_lt (LT.lt.trans_eq h234_235 (Eq.symm e0)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h036_046) (Eq.symm e)))
        (fun e2 => (split5 c12356
          (fun e3 => (split5 c12346
            (fun e => (ne_of_lt (LT.lt.trans_eq h134_135 (Eq.symm e3)) (Eq.symm e)))
            (fun e4 => (split5 c01256
              (fun e => (ne_of_lt (LT.lt.trans_eq h025_035 (Eq.symm e1)) (Eq.symm e)))
              (fun e => (unq 0 2 5 6 1 3 (by decide) e e0))
              (fun e5 => (split5 c01246
                (fun e => (ne_of_lt (LT.lt.trans_eq h024_035 (Eq.symm e1)) (Eq.symm e)))
                (fun e6 => (split5 c01346
                  (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e1)) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt e6 h124_134) e))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e0)) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h134_236 (Eq.symm e2)) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h136_236 (Eq.symm e2)) (Eq.symm e)))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h124_125 (Eq.symm e5)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans_eq h124_236 (Eq.symm e2)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans_eq h126_236 (Eq.symm e2)) (Eq.symm e)))))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h125_235 (Eq.symm e0)) h036_056) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h126_236 (Eq.symm e2)) h046_056) (Eq.symm e)))))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h036_136) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h036_146) (Eq.symm e)))
            (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e2) h046_146) (Eq.symm e)))))
          (fun e => (unq 1 3 5 6 0 2 (by decide) e1 e))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h036_136) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h036_156) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e2) h046_156) (Eq.symm e)))))))
      (fun e1 => (split5 c01256
        (fun e => (ne_of_lt (LT.lt.trans_eq h025_135 (Eq.symm e1)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans_eq h125_135 (Eq.symm e1)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h125_135 (Eq.symm e1)) h016_026) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h125_135 (Eq.symm e1)) h016_056) (Eq.symm e)))
        (fun e2 => (split5 c01246
          (fun e => (ne_of_lt (LT.lt.trans_eq h024_135 (Eq.symm e1)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans_eq h124_135 (Eq.symm e1)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_135 (Eq.symm e1)) h016_026) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_135 (Eq.symm e1)) h016_046) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans_eq h046_056 e2) e))))))
      (fun e => (ne_of_lt (LT.lt.trans_eq h135_235 (Eq.symm e0)) (Eq.symm e)))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h135_235 (Eq.symm e0)) h036_056) (Eq.symm e)))
      (fun e1 => (split5 c02346
        (fun e2 => (split5 c01346
          (fun e => (ne_of_lt (LT.lt.trans_eq h016_026 e2) e))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_026 e2) h034_134) e))
          (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e0)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_235 (Eq.symm e0)) h036_046) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans_eq h046_056 e1) e))))
        (fun e2 => (split5 c12346
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e2)) h026_126) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e2) h026_126) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e2) h026_136) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e2) h026_146) (Eq.symm e)))
          (fun e3 => (split5 c01346
            (fun e4 => (split5 c12356
              (fun e5 => (split5 c01246
                (fun e => (ne_of_lt (LT.lt.trans_eq h024_034 (Eq.symm e4)) (Eq.symm e)))
                (fun e6 => (split5 c02456
                  (fun e7 => (split5 c03456
                    (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e7) h026_036) (Eq.symm e)))
                    (fun e => (ne_of_lt (Eq.trans_lt e0 h235_345) e))
                    (fun e8 => (split5 c01456
                      (fun e => (ne_of_lt (Eq.trans_lt e4 h034_045) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e4 h034_145) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h145_345 (Eq.symm e8)) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h145_345 (Eq.symm e8)) h046_056) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt e1 h136_146) e))))
                    (fun e => (unq 0 3 4 6 2 5 (by decide) e2 e))
                    (fun e => (ne_of_lt (Eq.trans_lt e1 h136_346) e))))
                  (fun e => (ne_of_lt (Eq.trans_lt e2 h234_245) e))
                  (fun e => (unq 0 2 5 6 3 4 (by decide) e0 e))
                  (fun e => (unq 0 2 4 6 1 5 (by decide) e6 e))
                  (fun e => (ne_of_lt (Eq.trans_lt e1 h136_246) e))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h124_234 (Eq.symm e2)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_234 (Eq.symm e2)) h026_046) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e5 h135_235) (Eq.symm e0)) h036_046) (Eq.symm e)))))
              (fun e5 => (split5 c01246
                (fun e => (ne_of_lt (LT.lt.trans_eq h024_034 (Eq.symm e4)) (Eq.symm e)))
                (fun e6 => (unq 0 1 2 3 4 6 (by decide) (Eq.trans (Eq.symm e4) e6) (Eq.trans e0 (Eq.symm e5))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h124_234 (Eq.symm e2)) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_234 (Eq.symm e2)) h026_046) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e5 (Eq.symm e0)) h036_046) (Eq.symm e)))))
              (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h036_136) (Eq.symm e)))
              (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h036_156) (Eq.symm e)))
              (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e3) h146_156) (Eq.symm e)))))
            (fun e => (unq 0 3 4 6 1 2 (by decide) e e2))
            (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e0)) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e2)) h026_046) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans_eq h046_056 e1) e))))))
        (fun e => (ne_of_lt (LT.lt.trans_eq h234_235 (Eq.symm e0)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e0)) h036_046) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e1) h136_236) e))))))
    (fun e0 => (split5 c03456
      (fun e1 => (split5 c02456
        (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e1) e))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e1) h045_245) e))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e0) h235_245) e))
        (fun e => (ne_of_lt (Eq.trans_lt e0 h235_245) e))
        (fun e => (ne_of_lt (Eq.trans_lt e0 h235_246) e))))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_056 e0) h235_345) e))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e0) h235_345) e))
      (fun e => (ne_of_lt (Eq.trans_lt e0 h235_345) e))
      (fun e => (ne_of_lt (Eq.trans_lt e0 h235_346) e))))
    (fun e0 => (split5 c01356
      (fun e1 => (split5 c12356
        (fun e2 => (split5 c01256
          (fun e => (ne_of_lt (LT.lt.trans_eq h025_035 (Eq.symm e1)) (Eq.symm e)))
          (fun e3 => (split5 c01246
            (fun e => (ne_of_lt (LT.lt.trans_eq h024_035 (Eq.symm e1)) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans_eq h124_125 (Eq.symm e3)) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e3)) h016_026) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e3)) h016_046) (Eq.symm e)))
            (fun e4 => (split5 c01456
              (fun e => (ne_of_lt (Eq.trans_lt e1 h035_045) e))
              (fun e => (ne_of_lt (Eq.trans_lt e1 h035_145) e))
              (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e4 e2) h135_145) e))
              (fun e5 => (split5 c03456
                (fun e6 => (split5 c02456
                  (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e6) e))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e6) h045_245) e))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e4 e2) h135_245) e))
                  (fun e => (ne_of_lt (Eq.trans_lt e5 h145_245) e))
                  (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_056 e5) h145_345) e))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e4 e2) h135_345) e))
                (fun e => (ne_of_lt (Eq.trans_lt e5 h145_345) e))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))
              (fun e5 => (split5 c01245
                (fun e6 => (split5 c01345
                  (fun e => (ne_of_lt (Eq.trans_lt e6 h024_034) e))
                  (fun e => (ne_of_lt (Eq.trans_lt e6 h024_134) e))
                  (fun e => (unq 0 1 4 5 3 6 (by decide) e e5))
                  (fun e7 => (split5 c02345
                    (fun e8 => (split5 c01346
                      (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e1)) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e1 h035_045) e7) e))
                      (fun e9 => (split5 c02346
                        (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h025_026) (Eq.symm e)))
                        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e9) h134_234) e))
                        (fun e => (ne_of_lt (Eq.trans_lt e9 h134_234) e))
                        (fun e10 => (unq 1 2 4 5 0 3 (by decide) e6 (Eq.trans (Eq.trans (Eq.symm e2) (Eq.symm e4)) e10)))
                        (fun e => (ne_of_lt (Eq.trans_lt e4 h126_236) e))))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e7) h045_046) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt e4 h126_136) e))))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h025_045 e7) h134_234) e))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h035_045 e7) h134_234) e))
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h134_234) e))
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h134_235) e))))
                  (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h045_046 e4) e2) e))))
                (fun e6 => (split5 c03456
                  (fun e7 => (split5 c02456
                    (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e7) e))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e7) h045_245) e))
                    (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e4 e2) h135_245) e))
                    (fun e8 => (unq 3 4 5 6 0 2 (by decide) e7 (Eq.trans (Eq.symm e0) e8)))
                    (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h036_046 e4) e2) h135_345) e))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e4 e2) h135_345) e))
                  (fun e7 => (unq 1 3 5 6 0 4 (by decide) e1 (Eq.trans (Eq.symm e5) e7)))
                  (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))
                (fun e => (unq 0 1 4 5 2 6 (by decide) e e5))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h124_125 (Eq.symm e3)) e1) h035_045) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e3) e1) h035_045) (Eq.symm e)))))))))
          (fun e3 => (split5 c01456
            (fun e => (ne_of_lt (Eq.trans_lt e1 h035_045) e))
            (fun e => (ne_of_lt (Eq.trans_lt e1 h035_145) e))
            (fun e => (unq 0 1 5 6 2 4 (by decide) e3 e))
            (fun e4 => (split5 c03456
              (fun e5 => (split5 c02456
                (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e5) e))
                (fun e => (ne_of_lt (Eq.trans_lt e3 h125_245) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e4) h145_245) e))
                (fun e => (ne_of_lt (Eq.trans_lt e4 h145_245) e))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_056 e4) h145_345) e))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e4) h145_345) e))
              (fun e => (ne_of_lt (Eq.trans_lt e4 h145_345) e))
              (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))
            (fun e4 => (split5 c01246
              (fun e => (ne_of_lt (LT.lt.trans_eq h024_035 (Eq.symm e1)) (Eq.symm e)))
              (fun e5 => (split5 c01245
                (fun e6 => (split5 c02346
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h034_035 (Eq.symm e1)) h016_026) (Eq.symm e)))
                  (fun e7 => (split5 c01346
                    (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e1)) (Eq.symm e)))
                    (fun e => (ne_of_lt (Eq.trans_lt e5 h124_134) e))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e7)) h026_036) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e7)) h026_046) (Eq.symm e)))
                    (fun e8 => (split5 c01345
                      (fun e => (ne_of_lt (Eq.trans_lt e6 h024_034) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e6 h024_134) e))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e1) e5) h124_134) e))
                      (fun e9 => (split5 c02456
                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e9 h134_234) (Eq.symm e7)) (Eq.symm e)))
                        (fun e => (ne_of_lt (Eq.trans_lt e3 h125_245) e))
                        (fun e10 => (split5 c03456
                          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e9 h134_234) (Eq.symm e7)) h026_036) (Eq.symm e)))
                          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_046 e10) h245_345) e))
                          (fun e => (ne_of_lt (Eq.trans_lt e10 h245_345) e))
                          (fun e => (unq 0 3 4 6 2 5 (by decide) e7 e))
                          (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))
                        (fun e => (unq 0 2 4 6 1 5 (by decide) e5 e))
                        (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                      (fun e => (unq 0 1 3 4 5 6 (by decide) e e8))))))
                  (fun e => (unq 0 2 4 6 1 3 (by decide) e5 e))
                  (fun e7 => (split5 c02456
                    (fun e8 => (split5 c03456
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h026_036) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_046 e7) h234_345) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e7 h234_345) e))
                      (fun e9 => (unq 1 3 5 6 0 4 (by decide) e1 (Eq.trans (Eq.symm e4) e9)))
                      (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))
                    (fun e => (ne_of_lt (Eq.trans_lt e3 h125_245) e))
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h234_245) e))
                    (fun e => (unq 0 2 4 6 1 5 (by decide) e5 e))
                    (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h046_056 e0) e))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h015_016 e5) e))
                (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h025_035 (Eq.symm e1)) e5) e))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e5) e1) h035_045) (Eq.symm e)))
                (fun e6 => (split5 c02345
                  (fun e7 => (split5 c01345
                    (fun e => (ne_of_lt (LT.lt.trans_eq h015_025 e7) e))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h015_016 e5) h124_134) e))
                    (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e1) e5) h124_134) e))
                    (fun e8 => (unq 2 3 4 5 0 1 (by decide) e7 (Eq.trans (Eq.symm e6) e8)))
                    (fun e => (ne_of_lt (Eq.trans_lt e6 h125_135) e))))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h025_035 (Eq.symm e1)) e5) h124_234) e))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e1) e5) h124_234) e))
                  (fun e => (unq 0 2 3 5 4 6 (by decide) e e0))
                  (fun e => (ne_of_lt (Eq.trans_lt e6 h125_235) e))))))
              (fun e => (ne_of_lt (LT.lt.trans_eq h124_125 (Eq.symm e3)) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e3)) h026_046) (Eq.symm e)))
              (fun e5 => (split5 c03456
                (fun e6 => (split5 c02456
                  (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e6) e))
                  (fun e => (ne_of_lt (Eq.trans_lt e3 h125_245) e))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e5 e2) h135_245) e))
                  (fun e7 => (unq 3 4 5 6 0 2 (by decide) e6 (Eq.trans (Eq.symm e0) e7)))
                  (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h036_046 e5) e2) h135_345) e))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e5 e2) h135_345) e))
                (fun e6 => (unq 1 3 5 6 0 4 (by decide) e1 (Eq.trans (Eq.symm e4) e6)))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))))))
          (fun e => (ne_of_lt (LT.lt.trans_eq h125_236 (Eq.symm e0)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans_eq h126_236 (Eq.symm e0)) (Eq.symm e)))))
        (fun e => (unq 1 3 5 6 0 2 (by decide) e1 e))
        (fun e2 => (split5 c01256
          (fun e => (ne_of_lt (LT.lt.trans_eq h025_035 (Eq.symm e1)) (Eq.symm e)))
          (fun e3 => (split5 c01246
            (fun e => (ne_of_lt (LT.lt.trans_eq h024_035 (Eq.symm e1)) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans_eq h124_125 (Eq.symm e3)) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e3)) h016_026) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e3)) h016_046) (Eq.symm e)))
            (fun e4 => (split5 c03456
              (fun e5 => (split5 c02456
                (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e5) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e5) h045_245) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e4 h126_136) e2) h235_245) e))
                (fun e6 => (unq 3 4 5 6 0 2 (by decide) e5 (Eq.trans (Eq.symm e0) e6)))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_136 e2) h235_345) e))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e4 h126_136) e2) h235_345) e))
              (fun e5 => (split5 c02456
                (fun e6 => (unq 2 4 5 6 0 3 (by decide) e6 (Eq.trans (Eq.symm e0) e5)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_136 e2) h235_245) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e4 h126_136) e2) h235_245) e))
                (fun e => (ne_of_lt (LT.lt.trans_eq h245_345 (Eq.symm e5)) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
              (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))))
          (fun e3 => (split5 c01456
            (fun e => (ne_of_lt (Eq.trans_lt e1 h035_045) e))
            (fun e => (ne_of_lt (Eq.trans_lt e1 h035_145) e))
            (fun e => (unq 0 1 5 6 2 4 (by decide) e3 e))
            (fun e4 => (split5 c03456
              (fun e5 => (split5 c02456
                (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e5) e))
                (fun e => (ne_of_lt (Eq.trans_lt e3 h125_245) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e4) h145_245) e))
                (fun e => (ne_of_lt (Eq.trans_lt e4 h145_245) e))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_056 e4) h145_345) e))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e4) h145_345) e))
              (fun e => (ne_of_lt (Eq.trans_lt e4 h145_345) e))
              (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))
            (fun e4 => (split5 c01246
              (fun e => (ne_of_lt (LT.lt.trans_eq h024_035 (Eq.symm e1)) (Eq.symm e)))
              (fun e5 => (split5 c01245
                (fun e6 => (split5 c02346
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h034_035 (Eq.symm e1)) h016_026) (Eq.symm e)))
                  (fun e7 => (split5 c01346
                    (fun e => (ne_of_lt (LT.lt.trans_eq h034_035 (Eq.symm e1)) (Eq.symm e)))
                    (fun e => (ne_of_lt (Eq.trans_lt e5 h124_134) e))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e7)) h026_036) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e7)) h026_046) (Eq.symm e)))
                    (fun e8 => (split5 c03456
                      (fun e9 => (split5 c02456
                        (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e9) e))
                        (fun e => (ne_of_lt (Eq.trans_lt e3 h125_245) e))
                        (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e8 e2) h235_245) e))
                        (fun e => (unq 0 2 4 6 1 5 (by decide) e5 e))
                        (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_136 e2) h235_345) e))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e8 e2) h235_345) e))
                      (fun e => (unq 0 3 4 6 2 5 (by decide) e7 e))
                      (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))))
                  (fun e => (unq 0 2 4 6 1 3 (by decide) e5 e))
                  (fun e7 => (split5 c02456
                    (fun e8 => (split5 c03456
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h026_036) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_046 e7) h234_345) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e7 h234_345) e))
                      (fun e9 => (unq 1 3 5 6 0 4 (by decide) e1 (Eq.trans (Eq.symm e4) e9)))
                      (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))
                    (fun e => (ne_of_lt (Eq.trans_lt e3 h125_245) e))
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h234_245) e))
                    (fun e => (unq 0 2 4 6 1 5 (by decide) e5 e))
                    (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h046_056 e0) e))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h015_016 e5) e))
                (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h025_035 (Eq.symm e1)) e5) e))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e5) e1) h035_045) (Eq.symm e)))
                (fun e6 => (split5 c02345
                  (fun e7 => (split5 c01345
                    (fun e => (ne_of_lt (LT.lt.trans_eq h015_025 e7) e))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h015_016 e5) h124_134) e))
                    (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e1) e5) h124_134) e))
                    (fun e8 => (unq 2 3 4 5 0 1 (by decide) e7 (Eq.trans (Eq.symm e6) e8)))
                    (fun e => (ne_of_lt (Eq.trans_lt e6 h125_135) e))))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h025_035 (Eq.symm e1)) e5) h124_234) e))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans (Eq.symm e1) e5) h124_234) e))
                  (fun e => (unq 0 2 3 5 4 6 (by decide) e e0))
                  (fun e => (ne_of_lt (Eq.trans_lt e6 h125_235) e))))))
              (fun e => (ne_of_lt (LT.lt.trans_eq h124_125 (Eq.symm e3)) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e3)) h026_046) (Eq.symm e)))
              (fun e5 => (split5 c03456
                (fun e6 => (split5 c02456
                  (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e6) e))
                  (fun e => (ne_of_lt (Eq.trans_lt e3 h125_245) e))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e5 h126_136) e2) h235_245) e))
                  (fun e7 => (unq 1 2 5 6 3 4 (by decide) e2 (Eq.trans (Eq.symm e4) e7)))
                  (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_136 e2) h235_345) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e5 h126_136) e2) h235_345) e))
                (fun e6 => (unq 1 3 5 6 0 4 (by decide) e1 (Eq.trans (Eq.symm e4) e6)))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))))))
          (fun e => (ne_of_lt (LT.lt.trans_eq h125_236 (Eq.symm e0)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans_eq h126_236 (Eq.symm e0)) (Eq.symm e)))))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h235_236 (Eq.symm e0)) h056_156) (Eq.symm e)))
        (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h056_156) (Eq.symm e)))))
      (fun e1 => (split5 c01256
        (fun e => (ne_of_lt (LT.lt.trans_eq h025_135 (Eq.symm e1)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans_eq h125_135 (Eq.symm e1)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h125_135 (Eq.symm e1)) h016_026) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans_eq h125_236 (Eq.symm e0)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans_eq h126_236 (Eq.symm e0)) (Eq.symm e)))))
      (fun e1 => (split5 c01256
        (fun e2 => (split5 c12356
          (fun e3 => (split5 c01456
            (fun e => (ne_of_lt (Eq.trans_lt e2 h025_045) e))
            (fun e => (ne_of_lt (Eq.trans_lt e2 h025_145) e))
            (fun e => (unq 0 1 5 6 3 4 (by decide) e1 e))
            (fun e4 => (split5 c03456
              (fun e5 => (split5 c02456
                (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e5) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e1) h135_245) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e4) h145_245) e))
                (fun e => (ne_of_lt (Eq.trans_lt e4 h145_245) e))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
              (fun e => (ne_of_lt (Eq.trans_lt e1 h135_345) e))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_056 e4) h145_345) e))
              (fun e => (ne_of_lt (Eq.trans_lt e4 h145_345) e))
              (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))
            (fun e4 => (split5 c12456
              (fun e => (ne_of_lt (Eq.trans_lt e3 h135_145) e))
              (fun e => (ne_of_lt (Eq.trans_lt e3 h135_245) e))
              (fun e => (unq 1 2 5 6 0 4 (by decide) e2 e))
              (fun e5 => (split5 c03456
                (fun e6 => (split5 c02456
                  (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e6) e))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h026_156 e5) e))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h046_156 e5) e))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h056_156 e5) e))
                  (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                (fun e => (ne_of_lt (Eq.trans_lt e1 h135_345) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h046_156 e5) h245_345) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h056_156 e5) h245_345) e))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))
              (fun e5 => (split5 c01246
                (fun e => (ne_of_lt (LT.lt.trans_eq h024_025 (Eq.symm e2)) (Eq.symm e)))
                (fun e6 => (unq 0 1 4 5 2 6 (by decide) (Eq.trans (Eq.symm e2) e6) e4))
                (fun e6 => (split5 c01245
                  (fun e => (unq 1 2 4 5 0 6 (by decide) e e5))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h015_026 e6) e))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h025_026 e6) e))
                  (fun e7 => (split5 c02345
                    (fun e8 => (split5 c01345
                      (fun e => (ne_of_lt (LT.lt.trans_eq h015_025 e8) e))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h015_025 e8) h034_134) e))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h035_045 e7) h124_134) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e7 h124_134) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e7 h124_135) e))))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h025_026 e6) h124_234) e))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h035_045 e7) h124_234) e))
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h124_234) e))
                    (fun e => (ne_of_lt (Eq.trans_lt e7 h124_235) e))))
                  (fun e7 => (split5 c03456
                    (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e7 h125_135) (Eq.symm e1)) (Eq.symm e)))
                    (fun e => (ne_of_lt (Eq.trans_lt e1 h135_345) e))
                    (fun e8 => (split5 c02456
                      (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e6 h124_125) (Eq.symm e7)) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e6 h124_245) e))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h245_345 (Eq.symm e8)) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h245_345 (Eq.symm e8)) h046_056) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                    (fun e8 => (split5 c02456
                      (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e6 h124_125) (Eq.symm e7)) e))
                      (fun e => (ne_of_lt (Eq.trans_lt e6 h124_245) e))
                      (fun e9 => (split5 c02346
                        (fun e10 => (unq 0 1 2 3 4 6 (by decide) (Eq.trans (Eq.symm e10) e6) (Eq.trans e1 (Eq.symm e3))))
                        (fun e => (ne_of_lt (Eq.trans_lt e6 h124_234) e))
                        (fun e10 => (unq 1 2 4 5 3 6 (by decide) (Eq.trans (Eq.symm e1) e10) e5))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h234_245 (Eq.symm e9)) (Eq.symm e)))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h046_056 e0) e))))
                      (fun e => (ne_of_lt (LT.lt.trans_eq h245_345 (Eq.symm e8)) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                    (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_135 (Eq.symm e1)) h036_046) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e3 (Eq.symm e1)) h036_046) (Eq.symm e)))))))))
          (fun e3 => (split5 c12346
            (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e3)) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans_eq h234_235 (Eq.symm e3)) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e3)) h126_136) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e3)) h126_146) (Eq.symm e)))
            (fun e4 => (split5 c03456
              (fun e5 => (split5 c02456
                (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e5) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e1) h135_245) e))
                (fun e6 => (split5 c12456
                  (fun e7 => (unq 1 2 3 4 5 6 (by decide) (Eq.trans (Eq.symm e7) e3) e4))
                  (fun e => (ne_of_lt (Eq.trans_lt e3 h235_245) e))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e6) h046_146) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e6) h046_156) (Eq.symm e)))
                  (fun e7 => (split5 c01245
                    (fun e => (unq 1 2 4 5 0 6 (by decide) e e7))
                    (fun e8 => (split5 c01246
                      (fun e => (ne_of_lt (LT.lt.trans_eq h024_025 (Eq.symm e2)) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h015_016) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h015_026) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e8) h015_046) (Eq.symm e)))
                      (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e3 h235_245) (Eq.symm e6)) (Eq.symm e)))))
                    (fun e8 => (unq 0 1 4 5 2 6 (by decide) e8 (Eq.trans e0 (Eq.symm e4))))
                    (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h124_135 (Eq.symm e1)) e5) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h125_135 (Eq.symm e1)) e5) (Eq.symm e)))))))
                (fun e6 => (unq 1 2 5 6 0 4 (by decide) e2 (Eq.trans (Eq.trans e4 (Eq.symm e0)) e6)))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
              (fun e => (ne_of_lt (Eq.trans_lt e1 h135_345) e))
              (fun e5 => (split5 c23456
                (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans (LT.lt.trans_eq h245_345 (Eq.symm e5)) h046_056) e0) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e5) h046_056) e0) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e5) h046_246) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e5) h046_256) (Eq.symm e)))
                (fun e6 => (split5 c02456
                  (fun e7 => (split5 c12456
                    (fun e => (unq 2 4 5 6 0 1 (by decide) e7 e))
                    (fun e => (ne_of_lt (Eq.trans_lt e3 h235_245) e))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h245_345 (Eq.symm e5)) h046_146) (Eq.symm e)))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h245_345 (Eq.symm e5)) h046_156) (Eq.symm e)))
                    (fun e8 => (split5 c12345
                      (fun e => (unq 2 3 4 5 1 6 (by decide) e e6))
                      (fun e9 => (split5 c02346
                        (fun e => (ne_of_lt (LT.lt.trans_eq h034_045 (Eq.symm e7)) (Eq.symm e)))
                        (fun e10 => (unq 0 1 5 6 2 3 (by decide) (Eq.trans e10 (Eq.symm e9)) e1))
                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e9) h125_135) (Eq.symm e1)) (Eq.symm e)))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h234_345 (Eq.symm e5)) (Eq.symm e)))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h046_056 e0) e))))
                      (fun e => (unq 1 2 4 5 3 6 (by decide) e e8))
                      (fun e9 => (split5 c02346
                        (fun e => (ne_of_lt (LT.lt.trans_eq h034_045 (Eq.symm e7)) (Eq.symm e)))
                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e7 h045_145) e9) e))
                        (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt e1 h135_145) e9) e))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h234_345 (Eq.symm e5)) (Eq.symm e)))
                        (fun e => (ne_of_lt (LT.lt.trans_eq h046_056 e0) e))))
                      (fun e => (unq 2 4 5 6 0 1 (by decide) e7 (Eq.trans e3 (Eq.symm e))))))))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e1) h135_245) e))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h245_345 (Eq.symm e5)) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h245_345 (Eq.symm e5)) h046_056) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))))
              (fun e5 => (unq 1 3 5 6 2 4 (by decide) e3 (Eq.trans (Eq.trans e4 (Eq.symm e0)) e5)))
              (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))))
          (fun e => (unq 1 2 5 6 0 3 (by decide) e2 e))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h235_236 (Eq.symm e0)) h056_156) (Eq.symm e)))
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h056_156) (Eq.symm e)))))
        (fun e2 => (split5 c01246
          (fun e => (ne_of_lt (LT.lt.trans_eq h024_125 (Eq.symm e2)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans_eq h124_125 (Eq.symm e2)) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e2)) h016_026) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_125 (Eq.symm e2)) h016_046) (Eq.symm e)))
          (fun e3 => (split5 c12356
            (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e1) h036_046) e3) (Eq.symm e)))
            (fun e4 => (split5 c12346
              (fun e => (ne_of_lt (LT.lt.trans_eq h134_235 (Eq.symm e4)) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans_eq h234_235 (Eq.symm e4)) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e4)) h126_136) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e4)) h126_146) (Eq.symm e)))
              (fun e5 => (split5 c03456
                (fun e6 => (split5 c02456
                  (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e6) e))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e1) h135_245) e))
                  (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e3 e4) h235_245) e))
                  (fun e7 => (unq 3 4 5 6 0 2 (by decide) e6 (Eq.trans (Eq.symm e0) e7)))
                  (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                (fun e => (ne_of_lt (Eq.trans_lt e1 h135_345) e))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e3 e4) h235_345) e))
                (fun e6 => (unq 1 3 5 6 2 4 (by decide) e4 (Eq.trans (Eq.trans e5 (Eq.symm e0)) e6)))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))))
            (fun e4 => (split5 c12346
              (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans (LT.lt.trans_eq h134_135 (Eq.symm e1)) h036_046) e3) (Eq.symm e)))
              (fun e5 => (split5 c02345
                (fun e6 => (split5 c01346
                  (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e6) h025_125) (Eq.symm e2)) (Eq.symm e)))
                  (fun e7 => (unq 2 3 4 5 0 1 (by decide) e6 (Eq.trans (Eq.symm e2) e7)))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h134_135 (Eq.symm e1)) (Eq.symm e)))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h134_135 (Eq.symm e1)) h036_046) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt e3 h126_136) e))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h025_126 e5) e))
                (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h035_046 e3) e5) e))
                (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h045_046 e3) e5) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h045_046 e3) e5) h234_235) e))))
              (fun e => (ne_of_lt (LT.lt.trans_eq h234_235 (Eq.symm e4)) (Eq.symm e)))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h234_235 (Eq.symm e4)) h136_146) (Eq.symm e)))
              (fun e5 => (split5 c03456
                (fun e6 => (split5 c02456
                  (fun e => (ne_of_lt (LT.lt.trans_eq h026_036 e6) e))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e1) h135_245) e))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e3 h126_136) e4) h235_245) e))
                  (fun e7 => (unq 1 2 5 6 3 4 (by decide) e4 (Eq.trans (Eq.trans e5 (Eq.symm e0)) e7)))
                  (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                (fun e => (ne_of_lt (Eq.trans_lt e1 h135_345) e))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e3 h126_136) e4) h235_345) e))
                (fun e6 => (split5 c02456
                  (fun e7 => (unq 2 4 5 6 0 3 (by decide) e7 (Eq.trans (Eq.symm e0) e6)))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_036 e1) h135_245) e))
                  (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (Eq.trans_lt e3 h126_136) e4) h235_245) e))
                  (fun e => (ne_of_lt (LT.lt.trans_eq h245_345 (Eq.symm e6)) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt e0 h236_246) e))))
                (fun e => (ne_of_lt (Eq.trans_lt e0 h236_346) e))))))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h235_236 (Eq.symm e0)) h056_156) (Eq.symm e)))
            (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e0) h056_156) (Eq.symm e)))))))
        (fun e => (unq 0 1 5 6 2 3 (by decide) e e1))
        (fun e => (ne_of_lt (LT.lt.trans_eq h125_236 (Eq.symm e0)) (Eq.symm e)))
        (fun e => (ne_of_lt (LT.lt.trans_eq h126_236 (Eq.symm e0)) (Eq.symm e)))))
      (fun e => (ne_of_lt (LT.lt.trans_eq h135_236 (Eq.symm e0)) (Eq.symm e)))
      (fun e => (ne_of_lt (LT.lt.trans_eq h136_236 (Eq.symm e0)) (Eq.symm e))))))
end OrderedSeven

namespace HyperbolaEight
noncomputable def score (x y z : ℝ) : ℝ :=
  (1 + x*y) * (1 + y*z) * (1 + z*x) / (x*y*z)

lemma rotate (x y z : ℝ) : score x y z = score y z x := by
  unfold score
  congr 1 <;> ring

noncomputable def gap (x h k : ℝ) : ℝ := (x-h)^2 + (x⁻¹-k)^2

set_option maxHeartbeats 1000000 in
lemma model {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    4 * gap a ((a+b+c+(a*b*c)⁻¹)/2) ((a⁻¹+b⁻¹+c⁻¹+a*b*c)/2) =
    score (a^2) (b^2) (c^2) := by
  unfold gap score
  field_simp
  ring

lemma chord {a b h k u v : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (ab : a ≠ b)
    (p : gap a h k = gap b h k) (q : gap a u v = gap b u v) :
    (h-u)*a*b = k-v := by
  have t : (a-b)*((h-u)*a*b-(k-v)) = 0 := by
    calc _ = -(a*b)/2 * ((gap a h k - gap b h k) - (gap a u v - gap b u v)) := by
              unfold gap
              field_simp
              ring
         _ = 0 := by rw [p,q]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left (sub_ne_zero.mpr ab))

lemma radius {a b c h k R : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ea : gap a h k = R) (eb : gap b h k = R) (ec : gap c h k = R) :
    4*R = score (a^2) (b^2) (c^2) := by
  let u := (a+b+c+(a*b*c)⁻¹)/2
  let v := (a⁻¹+b⁻¹+c⁻¹+a*b*c)/2
  have A : 4 * gap a u v = score (a^2) (b^2) (c^2) := model ha hb hc
  have B := model hb hc ha
  have C := model hc ha hb
  rw [show (b+c+a+(b*c*a)⁻¹)/2 = u from by unfold u; ring,
      show (b⁻¹+c⁻¹+a⁻¹+b*c*a)/2 = v from by unfold v; ring,
      ← rotate (a^2) (b^2) (c^2)] at B
  rw [show (c+a+b+(c*a*b)⁻¹)/2 = u from by unfold u; ring,
      show (c⁻¹+a⁻¹+b⁻¹+c*a*b)/2 = v from by unfold v; ring,
      rotate (c^2) (a^2) (b^2)] at C
  have d := chord (h:=h) (k:=k) (u:=u) (v:=v) ha hb ab (ea.trans eb.symm) (by linarith)
  have e := chord (h:=h) (k:=k) (u:=u) (v:=v) ha hc ac (ea.trans ec.symm) (by linarith)
  have hu : h = u := by
    have : (h-u)*(a*(b-c)) = 0 := by linear_combination d - e
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (mul_ne_zero ha (sub_ne_zero.mpr bc)))
  have kv : k = v := by rw [hu] at d; linarith
  rw [← ea,hu,kv,A]
end HyperbolaEight

/- Two different apex parameters cannot balance the same two disjoint pairs. -/
namespace HyperbolaEight

set_option maxHeartbeats 800000 in
lemma difference {x y z w a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hw : 0 < w) (ha : 0 < a) (hb : 0 < b) :
    score x y a - score z w a - (score x y b - score z w b) =
    (a-b)*(x*y-z*w)*(1+1/(a*b*x*y*z*w)) := by
  unfold score
  field_simp
  ring

lemma balance {x y z w a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hw : 0 < w) (ha : 0 < a) (hb : 0 < b)
    (xz : x < z) (xw : x < w) (ab : a ≠ b)
    (ea : score x y a = score z w a) (eb : score x y b = score z w b) : False := by
  have prod : x*y = z*w := by
    have d := difference hx hy hz hw ha hb
    rw [ea,eb,sub_self,sub_self,sub_self] at d
    have h : 0 < 1+1/(a*b*x*y*z*w) := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp d.symm).resolve_right h.ne')).resolve_left
      (sub_ne_zero.mpr ab))
  have e : (1+y*a)*(1+a*x) = (1+w*a)*(1+a*z) := by
    unfold score at ea
    rw [prod,mul_assoc (1+z*w),mul_assoc (1+z*w)] at ea
    exact mul_left_cancel₀ (show 1+z*w ≠ 0 by positivity)
      ((div_left_inj' (show z*w*a ≠ 0 by positivity)).mp ea)
  have sum : x+y = z+w := by
    apply mul_right_cancel₀ ha.ne'
    linear_combination e - a^2 * prod
  have t : (z-x)*(w-x) = 0 := by linear_combination x * sum - prod
  exact (mul_pos (sub_pos.mpr xz) (sub_pos.mpr xw)).ne' t

end HyperbolaEight

open Finset EuclideanGeometry Erdos827
open scoped Classical
namespace HyperbolaEight

lemma half {α : Type*} (S : Finset α) (P : α → Prop) {n : ℕ} (h : 2*n ≤ S.card+1) :
    ∃ T ⊆ S, n ≤ T.card ∧ ((∀ x ∈ T, P x) ∨ (∀ x ∈ T, ¬ P x)) := by
  have all := card_filter_add_card_filter_not (s := S) P
  by_cases ok : n ≤ (S.filter P).card
  · exact ⟨_, filter_subset _ _, ok, Or.inl fun _ hx => (mem_filter.mp hx).2⟩
  · exact ⟨S.filter (fun x => ¬ P x), filter_subset _ _, by omega,
      Or.inr fun _ hx => (mem_filter.mp hx).2⟩



lemma step4 {x u y z : ℝ} (xp : 0 < x) (yp : 0 < y) (zp : 0 < z) (hu : x < u)
    (h : 1 < x*u*y*z) : score x y z < score u y z := by
  have up : 0 < u := xp.trans hu
  have D : score u y z - score x y z =
      (u-x)*(1+y*z)*(x*u*y*z-1)/(x*u*y*z) := by
    unfold score
    field_simp
    ring
  apply sub_pos.mp
  rw [D]
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr hu) (by positivity)) (sub_pos.mpr h)) (by positivity)




end HyperbolaEight

/- Lifting the seven-parameter certificate to a plane configuration. -/
open Finset EuclideanGeometry Erdos827
open scoped Classical
namespace HyperbolaEight

set_option maxHeartbeats 1500000 in
lemma of_ordered7 {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (p : ℕ → ℝ²) (sel : ∀ i < 7, p i ∈ X)
    (inj : ∀ i j, i < j → j < 7 → p i ≠ p j)
    (f : ℕ → ℕ → ℕ → ℝ) (mono : OrderedSeven.Increasing f) (unq : OrderedSeven.Unique f) (val : ℝ → ℝ)
    (spec : ∀ i j k, i < j → j < k → k < 7 → ∀ r,
      OnCircleOfRadius {p i,p j,p k} r → f i j k = val r) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  obtain ⟨a,b,c,d,e,hab,hgood⟩ := OrderedSeven.seven f mono unq
  obtain ⟨col,track,-⟩ := OMA.CircumradiusOverlap.radius_coloring X gp
  let Y : Finset ℝ² := {p a,p b,p c,p d,p e}
  have yx : Y ⊆ X := by
    intro x hx
    simp only [Y, mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> apply sel <;> omega
  have y5 : Y.card = 5 := by
    have hab0 := inj a b (by omega) (by omega)
    have hac0 := inj a c (by omega) (by omega)
    have had0 := inj a d (by omega) (by omega)
    have hae0 := inj a e (by omega) (by omega)
    have hbc0 := inj b c (by omega) (by omega)
    have hbd0 := inj b d (by omega) (by omega)
    have hbe0 := inj b e (by omega) (by omega)
    have hcd0 := inj c d (by omega) (by omega)
    have hce0 := inj c e (by omega) (by omega)
    have hde0 := inj d e (by omega) (by omega)
    simp [Y, hab0,hac0,had0,hae0,hbc0,hbd0,hbe0,hcd0,hce0,hde0]
  let g : Finset ℝ² → ℝ := fun T => val (col T)
  have member (i j k : ℕ) (h : i < j ∧ j < k ∧ k < 7 ∧ p i ∈ Y ∧ p j ∈ Y ∧ p k ∈ Y) :
      f i j k ∈ (Y.powersetCard 3).image g := by
    have sub : ({p i,p j,p k} : Finset ℝ²) ⊆ Y := by
      exact insert_subset h.2.2.2.1 (insert_subset h.2.2.2.2.1 (singleton_subset_iff.mpr h.2.2.2.2.2))
    have sz : ({p i,p j,p k} : Finset ℝ²).card = 3 :=
      card_eq_three.mpr ⟨_,_,_,inj i j (by omega) (by omega),inj i k (by omega) (by omega),
        inj j k (by omega) (by omega),rfl⟩
    refine mem_image.mpr ⟨_,mem_powersetCard.mpr ⟨sub,sz⟩,?_⟩
    exact (spec i j k h.1 h.2.1 h.2.2.1 _ ((track _ (sub.trans yx) sz _).mp rfl)).symm
  have sub : (OrderedSeven.Labels f a b c d e).toFinset ⊆ (Y.powersetCard 3).image g := by
    intro u hu
    simp only [List.mem_toFinset, OrderedSeven.Labels, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact member a b c (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member a b d (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member a b e (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member a c d (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member a c e (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member a d e (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member b c d (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member b c e (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member b d e (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member c d e (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
  have size := card_le_card sub
  rw [List.toFinset_card_of_nodup hgood] at size
  have ninj : Set.InjOn g (Y.powersetCard 3 : Set (Finset ℝ²)) := by
    apply card_image_iff.mp
    apply le_antisymm card_image_le
    rw [card_powersetCard, y5]
    exact size
  refine ⟨Y,yx,y5,?_⟩
  intro T ty U uy t3 u3 diff r hr hs
  apply diff
  exact ninj (mem_powersetCard.mpr ⟨ty,t3⟩) (mem_powersetCard.mpr ⟨uy,u3⟩)
    (congrArg val (((track T (ty.trans yx) t3 r).mpr hr).trans
      ((track U (uy.trans yx) u3 r).mpr hs).symm))

end HyperbolaEight

namespace HyperbolaEight

lemma placed7 (q : ℕ → ℝ) (i j a : ℕ) :
    OrderedSeven.placed (fun i j k => score (q i) (q j) (q k)) i j a =
      score (q i) (q j) (q a) := by
  unfold OrderedSeven.placed
  split_ifs
  · exact rotate _ _ _
  · change score (q i) (q a) (q j) = score (q i) (q j) (q a)
    unfold score
    congr 1 <;> ring
  · rfl

lemma unique7 (q : ℕ → ℝ) (hp : ∀ i < 7, 0 < q i)
    (lt : ∀ i j, i < j → j < 7 → q i < q j) :
    OrderedSeven.Unique (fun i j k => score (q i) (q j) (q k)) := by
  intro i j k l a b h ea eb
  simp only [placed7] at ea eb
  have ne : q a ≠ q b := by
    rcases lt_or_gt_of_ne (show a ≠ b by omega) with r|r
    · exact (lt _ _ r (by omega)).ne
    · exact (lt _ _ r (by omega)).ne'
  exact balance (hp i (by omega)) (hp l (by omega)) (hp j (by omega)) (hp k (by omega))
    (hp a (by omega)) (hp b (by omega)) (lt _ _ (by omega) (by omega))
    (lt _ _ (by omega) (by omega)) ne ea eb

set_option maxHeartbeats 1200000 in
lemma increasing7 (q : ℕ → ℝ) (pos : ∀ i < 7, 0 < q i)
    (lt : ∀ i j, i < j → j < 7 → q i < q j)
    (start : 1 < q 0*q 1*q 2*q 4) :
    OrderedSeven.Increasing (fun i j k => score (q i) (q j) (q k)) := by
  have wk : ∀ i j, i ≤ j → j < 7 → q i ≤ q j := by
    intro i j h hj
    rcases h.eq_or_lt with rfl|h
    · exact le_rfl
    · exact (lt i j h hj).le
  have four : ∀ i j k l, i < j → j < k → k < l → l < 7 → 4 ≤ l → 1 < q i*q j*q k*q l := by
    intro i j k l a b c d lb
    have p0 := pos 0 (by decide)
    have p1 := pos 1 (by decide)
    have p2 := pos 2 (by decide)
    have p4 := pos 4 (by decide)
    exact start.trans_le (mul_le_mul (mul_le_mul (mul_le_mul (wk 0 i (by omega) (by omega))
      (wk 1 j (by omega) (by omega)) p1.le (pos i (by omega)).le)
      (wk 2 k (by omega) (by omega)) p2.le (mul_pos (pos i (by omega)) (pos j (by omega))).le)
      (wk 4 l (by omega) d) p4.le
      (mul_pos (mul_pos (pos i (by omega)) (pos j (by omega))) (pos k (by omega))).le)
  intro a b c d e g H
  have A : c = g ∨ score (q a) (q b) (q c) < score (q a) (q b) (q g) := by
    rcases eq_or_ne c g with h|h
    · exact Or.inl h
    right
    rw [← rotate (q c) (q a) (q b),← rotate (q g) (q a) (q b)]
    apply step4 (pos _ (by omega)) (pos _ (by omega)) (pos _ (by omega))
      (lt c g (by omega) (by omega))
    convert four a b c g (by omega) (by omega) (by omega) (by omega)  (by omega) using 1
    ring
  have B : b = e ∨ score (q a) (q b) (q g) < score (q a) (q e) (q g) := by
    rcases eq_or_ne b e with h|h
    · exact Or.inl h
    right
    rw [rotate (q a) (q b) (q g),rotate (q a) (q e) (q g)]
    apply step4 (pos _ (by omega)) (pos _ (by omega)) (pos _ (by omega))
      (lt b e (by omega) (by omega))
    convert four a b e g (by omega) (by omega) (by omega) (by omega)  (by omega) using 1
    ring
  have C : a = d ∨ score (q a) (q e) (q g) < score (q d) (q e) (q g) := by
    rcases eq_or_ne a d with h|h
    · exact Or.inl h
    exact Or.inr (step4 (pos _ (by omega)) (pos _ (by omega)) (pos _ (by omega))
      (lt a d (by omega) (by omega)) (four a d e g (by omega) (by omega) (by omega) (by omega) (by omega) ))
  rcases A with rfl|A <;> rcases B with rfl|B <;> rcases C with rfl|C
  · omega
  all_goals first | assumption | exact A.trans B | exact A.trans C | exact B.trans C | exact (A.trans B).trans C

lemma ordered10 (S : Finset ℝ²) (t : ℝ² → ℝ) (card : 19 ≤ S.card)
    (inj : Set.InjOn t (S : Set ℝ²)) :
    ∃ p : ℕ → ℝ², (∀ i < 10, p i ∈ S) ∧
      (∀ i j, i < j → j < 10 → (t (p i))^2 < (t (p j))^2) := by
  obtain ⟨T,ts,ht,sign⟩ := half S (fun x => 0 ≤ t x) (n:=10) (by omega)
  let v := fun x => (t x)^2
  have hi : Set.InjOn v (T : Set ℝ²) := by
    intro a ha b hb eq
    apply inj (ts ha) (ts hb)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e
    · exact e
    · rcases sign with s|s <;> linarith [s a ha,s b hb]
  have big : 10 ≤ (T.image v).card := by rwa [card_image_of_injOn hi]
  obtain ⟨W,ws,wc⟩ := exists_subset_card_eq big
  have pre : ∀ i : Fin 10, ∃ x ∈ T, v x = W.orderEmbOfFin wc i :=
    fun i => mem_image.mp (ws (W.orderEmbOfFin_mem wc i))
  choose b bt bv using pre
  let p : ℕ → ℝ² := fun i => if h : i < 10 then b ⟨i,h⟩ else 0
  refine ⟨p,fun i h => by simpa [p,h] using ts (bt ⟨i,h⟩),?_⟩
  intro i j ij j10
  have i10 := ij.trans j10
  change v (p i) < v (p j)
  simp only [p, dif_pos i10, dif_pos j10, bv]
  exact (W.orderEmbOfFin wc).strictMono (show (⟨i,i10⟩ : Fin 10) < ⟨j,j10⟩ from ij)



set_option maxHeartbeats 1200000 in
theorem selected7 {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (p : ℕ → ℝ²) (ps : ∀ i < 7, p i ∈ X) (t : ℝ² → ℝ) (A : ℝ)
    (nz0 : ∀ i < 7, t (p i) ≠ 0)
    (lt : ∀ i j, i < j → j < 7 → (t (p i))^2 < (t (p j))^2)
    (start : 1 < (t (p 0))^2*(t (p 1))^2*(t (p 2))^2*(t (p 4))^2)
    (metric : ∀ z : ℝ², ∃ h k : ℝ, ∀ i < 7, gap (t (p i)) h k = A*dist (p i) z^2) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  let q := fun i => (t (p i))^2
  have ne : ∀ i j, i < j → j < 7 → t (p i) ≠ t (p j) :=
    fun i j ij j8 e => (lt i j ij j8).ne (congrArg (fun z : ℝ => z^2) e)
  refine of_ordered7 gp p ps (fun i j ij j8 e => ne i j ij j8 (congrArg t e))
    (fun i j k => score (q i) (q j) (q k))
    (increasing7 q (fun i hi => sq_pos_of_ne_zero (nz0 i hi)) lt start)
    (unique7 q (fun i hi => sq_pos_of_ne_zero (nz0 i hi)) lt)
    (fun r => 4*(A*r^2)) ?_
  intro i j k ij jk k8 r circ
  obtain ⟨o,ho⟩ := circ
  obtain ⟨h,l,metric'⟩ := metric o
  symm
  apply radius (h:=h) (k:=l) (nz0 i (by omega)) (nz0 j (by omega)) (nz0 k k8)
    (ne i j ij (by omega)) (ne i k (ij.trans jk) k8) (ne j k jk k8)
  · rw [metric' i (by omega),ho _ (by simp)]
  · rw [metric' j (by omega),ho _ (by simp)]
  · rw [metric' k k8,ho _ (by simp)]

end HyperbolaEight

/- A five-point initial segment and four unordered additional points. -/
namespace LowNine
def Increasing (f : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ a b c d e g : ℕ, (a < b ∧ b < c ∧ c < 9 ∧ d < e ∧ e < g ∧ g < 9 ∧ b < 5 ∧ e < 5 ∧ (c < 5 ∨ c = g) ∧
    a ≤ d ∧ b ≤ e ∧ c ≤ g ∧ (a < d ∨ b < e ∨ c < g)) → f a b c < f d e g

def Labels (f : ℕ → ℕ → ℕ → ℝ) (a b c d e : ℕ) : List ℝ :=
  [f a b c, f a b d, f a b e, f a c d, f a c e, f a d e, f b c d, f b c e, f b d e, f c d e]

private theorem split5 {A B C D E : Prop} (s : A ∨ B ∨ C ∨ D ∨ E)
    (a : A → False) (b : B → False) (c : C → False) (d : D → False) (e : E → False) : False :=
  s.elim a fun h => h.elim b fun h => h.elim c fun h => h.elim d e

set_option maxHeartbeats 2000000 in
private theorem collisions (f : ℕ → ℕ → ℕ → ℝ) (mono : Increasing f)
    (no : ¬ ∃ a b c d e : ℕ, (a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < 9 ∧ d < 5) ∧ (Labels f a b c d e).Nodup)
    (a b c d e : ℕ) (h : a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < 9 ∧ d < 5) :
    f a b e = f a c d ∨ f a b e = f b c d ∨ f a c e = f b c d ∨ f a d e = f b c d ∨ f a d e = f b c e := by
  by_contra hn
  push Not at hn
  obtain ⟨g0,g1,g2,g3,g4⟩ := hn
  apply no
  refine ⟨a,b,c,d,e,h,?_⟩
  have n01 : f a b c ≠ f a b d := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n02 : f a b c ≠ f a b e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n03 : f a b c ≠ f a c d := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n04 : f a b c ≠ f a c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n05 : f a b c ≠ f a d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n06 : f a b c ≠ f b c d := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n07 : f a b c ≠ f b c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n08 : f a b c ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n09 : f a b c ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n12 : f a b d ≠ f a b e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n13 : f a b d ≠ f a c d := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n14 : f a b d ≠ f a c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n15 : f a b d ≠ f a d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n16 : f a b d ≠ f b c d := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n17 : f a b d ≠ f b c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n18 : f a b d ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n19 : f a b d ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n24 : f a b e ≠ f a c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n25 : f a b e ≠ f a d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n27 : f a b e ≠ f b c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n28 : f a b e ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n29 : f a b e ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n34 : f a c d ≠ f a c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n35 : f a c d ≠ f a d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n36 : f a c d ≠ f b c d := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n37 : f a c d ≠ f b c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n38 : f a c d ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n39 : f a c d ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n45 : f a c e ≠ f a d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n47 : f a c e ≠ f b c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n48 : f a c e ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n49 : f a c e ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n58 : f a d e ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n59 : f a d e ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n67 : f b c d ≠ f b c e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n68 : f b c d ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n69 : f b c d ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n78 : f b c e ≠ f b d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n79 : f b c e ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  have n89 : f b d e ≠ f c d e := ne_of_lt (mono _ _ _ _ _ _ (by omega))
  simp only [Labels, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true,
    not_or, List.nodup_nil, and_true]
  repeat' first | constructor | assumption

noncomputable def placed (f : ℕ → ℕ → ℕ → ℝ) (i j a : ℕ) : ℝ :=
  if a < i then f a i j else if a < j then f i a j else f i j a

def Unique (f : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ i j k l a b : ℕ, (i < j ∧ j < k ∧ k < l ∧ l < 9 ∧ a < 9 ∧ b < 9 ∧ a ≠ b) →
    placed f i l a = placed f j k a → placed f i l b = placed f j k b → False


def Apart (f : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ a b i j : ℕ, (a < b ∧ b < i ∧ b < j ∧ i < 9 ∧ j < 9 ∧ i ≠ j) →
    f a b i ≠ f a b j

def NoFive (f : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ¬ ∃ a b c d e : ℕ, (a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < 9 ∧ d < 5) ∧ (Labels f a b c d e).Nodup

def option (f : ℕ → ℕ → ℕ → ℝ) (t k : ℕ) : Prop :=
  match k with
  | 0 => f 0 1 t = f 0 2 3
  | 1 => f 0 1 t = f 1 2 3
  | 2 => f 0 2 t = f 1 2 3
  | 3 => f 0 3 t = f 1 2 3
  | _ => f 0 3 t = f 1 2 t

def Distinct (r s t u : ℕ) : Prop :=
  5 ≤ r ∧ r < 9 ∧ 5 ≤ s ∧ s < 9 ∧ 5 ≤ t ∧ t < 9 ∧ 5 ≤ u ∧ u < 9 ∧
  r ≠ s ∧ r ≠ t ∧ r ≠ u ∧ s ≠ t ∧ s ≠ u ∧ t ≠ u


set_option maxHeartbeats 3000000 in
private theorem branch0 (f : ℕ → ℕ → ℕ → ℝ) (mono : Increasing f) (unq : Unique f)
    (apart : Apart f) (no : NoFive f) (r s t u : ℕ) (D : Distinct r s t u)
    (e0 : option f 4 0)
    (e1 : option f r 1)
    (e2 : option f s 2)
    (e3 : option f t 3)
    (e4 : option f u 4) : False := by
  unfold Distinct at D
  simp only [option] at e0 e1 e2 e3 e4
  have c01247 := collisions f mono no 0 1 2 4 t (by omega)
  have c01347 := collisions f mono no 0 1 3 4 t (by omega)
  have c02347 := collisions f mono no 0 2 3 4 t (by omega)
  have c12347 := collisions f mono no 1 2 3 4 t (by omega)
  have c01246 := collisions f mono no 0 1 2 4 s (by omega)
  have c02346 := collisions f mono no 0 2 3 4 s (by omega)
  have c12346 := collisions f mono no 1 2 3 4 s (by omega)
  have c01346 := collisions f mono no 0 1 3 4 s (by omega)
  have c01245 := collisions f mono no 0 1 2 4 r (by omega)
  have c01345 := collisions f mono no 0 1 3 4 r (by omega)
  have c02345 := collisions f mono no 0 2 3 4 r (by omega)
  have c12345 := collisions f mono no 1 2 3 4 r (by omega)
  have c01248 := collisions f mono no 0 1 2 4 u (by omega)
  have c01348 := collisions f mono no 0 1 3 4 u (by omega)
  have h024_034 := mono 0 2 4 0 3 4 (by omega)
  have h024_134 := mono 0 2 4 1 3 4 (by omega)
  have h123_134 := mono 1 2 3 1 3 4 (by omega)
  have h016_026 := mono 0 1 s 0 2 s (by omega)
  have h123_124 := mono 1 2 3 1 2 4 (by omega)
  have h034_037 := mono 0 3 4 0 3 t (by omega)
  have h123_234 := mono 1 2 3 2 3 4 (by omega)
  have h036_046 := mono 0 3 s 0 4 s (by omega)
  have h124_234 := mono 1 2 4 2 3 4 (by omega)
  have h124_236 := mono 1 2 4 2 3 s (by omega)
  have h134_234 := mono 1 3 4 2 3 4 (by omega)
  have h036_136 := mono 0 3 s 1 3 s (by omega)
  have h036_146 := mono 0 3 s 1 4 s (by omega)
  have h126_236 := mono 1 2 s 2 3 s (by omega)
  have h024_026 := mono 0 2 4 0 2 s (by omega)
  have h015_025 := mono 0 1 r 0 2 r (by omega)
  have h124_134 := mono 1 2 4 1 3 4 (by omega)
  have h124_128 := mono 1 2 4 1 2 u (by omega)
  have h038_048 := mono 0 3 u 0 4 u (by omega)
  have h035_135 := mono 0 3 r 1 3 r (by omega)
  have h035_145 := mono 0 3 r 1 4 r (by omega)
  have h135_235 := mono 1 3 r 2 3 r (by omega)
  have h035_045 := mono 0 3 r 0 4 r (by omega)
  have h124_135 := mono 1 2 4 1 3 r (by omega)
  have h126_136 := mono 1 2 s 1 3 s (by omega)
  have h027_037 := mono 0 2 t 0 3 t (by omega)
  have h134_237 := mono 1 3 4 2 3 t (by omega)
  have h025_035 := mono 0 2 r 0 3 r (by omega)
  have h124_235 := mono 1 2 4 2 3 r (by omega)
  have h125_235 := mono 1 2 r 2 3 r (by omega)
  have h025_045 := mono 0 2 r 0 4 r (by omega)
  have h134_235 := mono 1 3 4 2 3 r (by omega)
  have h017_037 := mono 0 1 t 0 3 t (by omega)
  have h017_027 := mono 0 1 t 0 2 t (by omega)
  have h127_237 := mono 1 2 t 2 3 t (by omega)
  have h127_137 := mono 1 2 t 1 3 t (by omega)
  have u273401 := unq 2 3 4 t 0 1 (by omega)
  simp [placed,show 0 < t by omega,show 1 < t by omega] at u273401
  have u142306 := unq 1 2 3 4 0 s (by omega)
  simp [placed,show ¬ s < 1 by omega,show ¬ s < 4 by omega,show ¬ s < 2 by omega,show ¬ s < 3 by omega] at u142306
  have u172403 := unq 1 2 4 t 0 3 (by omega)
  simp [placed,show 0 < t by omega,show 3 < t by omega] at u172403
  have u163402 := unq 1 3 4 s 0 2 (by omega)
  simp [placed,show 0 < s by omega,show 2 < s by omega] at u163402
  have u041358 := unq 0 1 3 4 r u (by omega)
  simp [placed,show ¬ r < 0 by omega,show ¬ r < 4 by omega,show ¬ r < 1 by omega,show ¬ r < 3 by omega,show ¬ u < 0 by omega,show ¬ u < 4 by omega,show ¬ u < 1 by omega,show ¬ u < 3 by omega] at u041358
  have u031258 := unq 0 1 2 3 r u (by omega)
  simp [placed,show ¬ r < 0 by omega,show ¬ r < 3 by omega,show ¬ r < 1 by omega,show ¬ r < 2 by omega,show ¬ u < 0 by omega,show ¬ u < 3 by omega,show ¬ u < 1 by omega,show ¬ u < 2 by omega] at u031258
  have u142305 := unq 1 2 3 4 0 r (by omega)
  simp [placed,show ¬ r < 1 by omega,show ¬ r < 4 by omega,show ¬ r < 2 by omega,show ¬ r < 3 by omega] at u142305
  have u041256 := unq 0 1 2 4 r s (by omega)
  simp [placed,show ¬ r < 0 by omega,show ¬ r < 4 by omega,show ¬ r < 1 by omega,show ¬ r < 2 by omega,show ¬ s < 0 by omega,show ¬ s < 4 by omega,show ¬ s < 1 by omega,show ¬ s < 2 by omega] at u041256
  have u142307 := unq 1 2 3 4 0 t (by omega)
  simp [placed,show ¬ t < 1 by omega,show ¬ t < 4 by omega,show ¬ t < 2 by omega,show ¬ t < 3 by omega] at u142307
  have u052314 := unq 0 2 3 r 1 4 (by omega)
  simp [placed,show 1 < r by omega,show 4 < r by omega] at u052314
  have u051423 := unq 0 1 4 r 2 3 (by omega)
  simp [placed,show 2 < r by omega,show 3 < r by omega] at u051423
  have u041357 := unq 0 1 3 4 r t (by omega)
  simp [placed,show ¬ r < 0 by omega,show ¬ r < 4 by omega,show ¬ r < 1 by omega,show ¬ r < 3 by omega,show ¬ t < 0 by omega,show ¬ t < 4 by omega,show ¬ t < 1 by omega,show ¬ t < 3 by omega] at u041357
  have u071234 := unq 0 1 2 t 3 4 (by omega)
  simp [placed,show 3 < t by omega,show 4 < t by omega] at u071234
  have u173402 := unq 1 3 4 t 0 2 (by omega)
  simp [placed,show 0 < t by omega,show 2 < t by omega] at u173402
  have u041267 := unq 0 1 2 4 s t (by omega)
  simp [placed,show ¬ s < 0 by omega,show ¬ s < 4 by omega,show ¬ s < 1 by omega,show ¬ s < 2 by omega,show ¬ t < 0 by omega,show ¬ t < 4 by omega,show ¬ t < 1 by omega,show ¬ t < 2 by omega] at u041267
  exact (split5 c01247
    (fun e5 => (split5 c01347
      (fun e => (ne_of_lt (Eq.trans_lt e5 h024_034) e))
      (fun e => (ne_of_lt (Eq.trans_lt e5 h024_134) e))
      (fun e => (ne_of_lt (Eq.trans_lt e3 h123_134) e))
      (fun e6 => (split5 c02347
        (fun e7 => (split5 c12347
          (fun e => (u273401 e7 e))
          (fun e8 => (split5 c01246
            (fun e => (apart 0 1 s t (by omega) (Eq.trans e (Eq.symm e5))))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_026 e2) h123_124) e))
            (fun e => (ne_of_lt (Eq.trans_lt e2 h123_124) e))
            (fun e9 => (split5 c02346
              (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h034_037 e3) (Eq.symm e2)) (Eq.symm e)))
              (fun e => (ne_of_lt (Eq.trans_lt e2 h123_234) e))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_046 e9) h124_234) e))
              (fun e => (ne_of_lt (Eq.trans_lt e9 h124_234) e))
              (fun e => (ne_of_lt (Eq.trans_lt e9 h124_236) e))))
            (fun e9 => (split5 c02346
              (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h034_037 e3) (Eq.symm e2)) (Eq.symm e)))
              (fun e => (ne_of_lt (Eq.trans_lt e2 h123_234) e))
              (fun e10 => (split5 c12346
                (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e10)) h036_046) e9) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e10) h036_046) e9) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e10) h036_136) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e10) h036_146) (Eq.symm e)))
                (fun e => (u142306 e0 e))))
              (fun e => (apart 1 2 s t (by omega) (Eq.trans (Eq.trans (Eq.symm e9) e) (Eq.symm e8))))
              (fun e => (ne_of_lt (Eq.trans_lt e9 h126_236) e))))))
          (fun e => (u172403 e5 e))
          (fun e8 => (split5 c01246
            (fun e => (apart 0 1 s t (by omega) (Eq.trans e (Eq.symm e5))))
            (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_026 e2) h123_124) e))
            (fun e => (ne_of_lt (Eq.trans_lt e2 h123_124) e))
            (fun e9 => (split5 c02346
              (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h034_037 e3) (Eq.symm e2)) (Eq.symm e)))
              (fun e => (ne_of_lt (Eq.trans_lt e2 h123_234) e))
              (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_046 e9) h124_234) e))
              (fun e => (ne_of_lt (Eq.trans_lt e9 h124_234) e))
              (fun e => (ne_of_lt (Eq.trans_lt e9 h124_236) e))))
            (fun e9 => (split5 c02346
              (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h034_037 e3) (Eq.symm e2)) (Eq.symm e)))
              (fun e => (ne_of_lt (Eq.trans_lt e2 h123_234) e))
              (fun e10 => (split5 c12346
                (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans (LT.lt.trans_eq h134_234 (Eq.symm e10)) h036_046) e9) (Eq.symm e)))
                (fun e => (ne_of_lt (LT.lt.trans_eq (Eq.trans_lt (Eq.symm e10) h036_046) e9) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e10) h036_136) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e10) h036_146) (Eq.symm e)))
                (fun e => (u142306 e0 e))))
              (fun e10 => (split5 c01346
                (fun e => (u163402 e (Eq.trans (Eq.symm e9) e10)))
                (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_026 e2) h123_134) e))
                (fun e11 => (split5 c01245
                  (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h024_026 e2) (Eq.symm e1)) (Eq.symm e)))
                  (fun e => (ne_of_lt (Eq.trans_lt e1 h123_124) e))
                  (fun e12 => (split5 c01345
                    (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h034_037 e3) (Eq.symm e1)) (Eq.symm e)))
                    (fun e => (ne_of_lt (Eq.trans_lt e1 h123_134) e))
                    (fun e => (apart 0 3 r s (by omega) (Eq.trans e (Eq.symm e11))))
                    (fun e => (apart 0 4 r t (by omega) (Eq.trans e (Eq.symm e6))))
                    (fun e13 => (split5 c02345
                      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h034_037 e3) (Eq.symm e1)) h015_025) (Eq.symm e)))
                      (fun e => (ne_of_lt (Eq.trans_lt e12 h124_234) e))
                      (fun e14 => (split5 c12345
                        (fun e15 => (split5 c01248
                          (fun e => (apart 0 1 t u (by omega) (Eq.trans e5 (Eq.symm e))))
                          (fun e16 => (split5 c01348
                            (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans (LT.lt.trans_eq h034_037 e3) h123_124) (Eq.symm e16)) (Eq.symm e)))
                            (fun e => (ne_of_lt (Eq.trans_lt e16 h124_134) e))
                            (fun e => (apart 0 3 s u (by omega) (Eq.trans e11 (Eq.symm e))))
                            (fun e => (apart 0 4 t u (by omega) (Eq.trans e6 (Eq.symm e))))
                            (fun e => (u041358 e13 e))))
                          (fun e => (apart 0 2 r u (by omega) (Eq.trans e12 (Eq.symm e))))
                          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h124_128 (Eq.symm e4)) h038_048) (Eq.symm e)))
                          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e4) h038_048) (Eq.symm e)))))
                        (fun e => (u031258 (Eq.trans e14 (Eq.symm e)) e4))
                        (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e14) h035_135) (Eq.symm e)))
                        (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e14) h035_145) (Eq.symm e)))
                        (fun e => (u142305 e0 e))))
                      (fun e => (apart 0 4 r s (by omega) (Eq.trans e (Eq.symm e10))))
                      (fun e => (ne_of_lt (Eq.trans_lt e13 h135_235) e))))))
                  (fun e12 => (split5 c01345
                    (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h034_037 e3) (Eq.symm e1)) (Eq.symm e)))
                    (fun e => (ne_of_lt (Eq.trans_lt e1 h123_134) e))
                    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h035_045 e12) h124_134) e))
                    (fun e => (ne_of_lt (Eq.trans_lt e12 h124_134) e))
                    (fun e => (ne_of_lt (Eq.trans_lt e12 h124_135) e))))
                  (fun e => (u041256 e e9))))
                (fun e => (ne_of_lt (LT.lt.trans_eq h134_234 (Eq.symm e10)) (Eq.symm e)))
                (fun e => (ne_of_lt (Eq.trans_lt e9 h126_136) e))))
              (fun e => (ne_of_lt (Eq.trans_lt e9 h126_236) e))))))
          (fun e => (u142307 e0 e))))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h027_037 e3) h123_234) e))
        (fun e => (ne_of_lt (Eq.trans_lt e3 h123_234) e))
        (fun e => (ne_of_lt (Eq.trans_lt e6 h134_234) e))
        (fun e => (ne_of_lt (Eq.trans_lt e6 h134_237) e))))
      (fun e6 => (split5 c01345
        (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h034_037 e3) (Eq.symm e1)) (Eq.symm e)))
        (fun e => (ne_of_lt (Eq.trans_lt e1 h123_134) e))
        (fun e7 => (split5 c02345
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h034_037 e3) (Eq.symm e1)) h015_025) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h025_035 e7) h134_234) e))
          (fun e => (ne_of_lt (Eq.trans_lt e7 h134_234) e))
          (fun e => (u052314 e1 e))
          (fun e8 => (split5 c01245
            (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h024_026 e2) (Eq.symm e1)) (Eq.symm e)))
            (fun e => (ne_of_lt (Eq.trans_lt e1 h123_124) e))
            (fun e => (u051423 e e7))
            (fun e => (ne_of_lt (LT.lt.trans_eq h124_235 (Eq.symm e8)) (Eq.symm e)))
            (fun e => (ne_of_lt (LT.lt.trans_eq h125_235 (Eq.symm e8)) (Eq.symm e)))))))
        (fun e7 => (split5 c02345
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq (LT.lt.trans_eq h034_037 e3) (Eq.symm e1)) h015_025) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h025_045 e7) h134_234) e))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h035_045 e7) h134_234) e))
          (fun e => (ne_of_lt (Eq.trans_lt e7 h134_234) e))
          (fun e => (ne_of_lt (Eq.trans_lt e7 h134_235) e))))
        (fun e => (u041357 e e6))))))
    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h017_037 e3) h123_124) e))
    (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h027_037 e3) h123_124) e))
    (fun e => (u071234 e3 e))
    (fun e5 => (split5 c01246
      (fun e6 => (split5 c01347
        (fun e7 => (split5 c02347
          (fun e => (ne_of_lt (Eq.trans_lt (Eq.symm e7) h017_027) (Eq.symm e)))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h027_037 e3) h123_234) e))
          (fun e => (ne_of_lt (Eq.trans_lt e3 h123_234) e))
          (fun e => (u173402 e7 (Eq.trans (Eq.symm e5) e)))
          (fun e => (ne_of_lt (Eq.trans_lt e5 h127_237) e))))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h017_037 e3) h123_134) e))
        (fun e => (ne_of_lt (Eq.trans_lt e3 h123_134) e))
        (fun e7 => (split5 c02347
          (fun e => (u273401 e (Eq.trans (Eq.symm e5) e7)))
          (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h027_037 e3) h123_234) e))
          (fun e => (ne_of_lt (Eq.trans_lt e3 h123_234) e))
          (fun e => (ne_of_lt (Eq.trans_lt e7 h134_234) e))
          (fun e => (ne_of_lt (Eq.trans_lt e5 h127_237) e))))
        (fun e => (ne_of_lt (Eq.trans_lt e5 h127_137) e))))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h016_026 e2) h123_124) e))
      (fun e => (ne_of_lt (Eq.trans_lt e2 h123_124) e))
      (fun e6 => (split5 c02346
        (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h034_037 e3) (Eq.symm e2)) (Eq.symm e)))
        (fun e => (ne_of_lt (Eq.trans_lt e2 h123_234) e))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_046 e6) h124_234) e))
        (fun e => (ne_of_lt (Eq.trans_lt e6 h124_234) e))
        (fun e => (ne_of_lt (Eq.trans_lt e6 h124_236) e))))
      (fun e => (u041267 e e5)))))

set_option maxHeartbeats 3000000 in
private theorem branch1 (f : ℕ → ℕ → ℕ → ℝ) (mono : Increasing f) (unq : Unique f)
    (apart : Apart f) (no : NoFive f) (r s t u : ℕ) (D : Distinct r s t u)
    (e0 : option f 4 1)
    (e1 : option f r 0)
    (e2 : option f s 2)
    (e3 : option f t 3)
    (e4 : option f u 4) : False := by
  unfold Distinct at D
  simp only [option] at e0 e1 e2 e3 e4
  have h023_123 := mono 0 2 3 1 2 3 (by omega)
  have h014_015 := mono 0 1 4 0 1 r (by omega)
  exact (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h023_123 (Eq.symm e0)) h014_015) (Eq.symm e1))

set_option maxHeartbeats 3000000 in
private theorem branch2 (f : ℕ → ℕ → ℕ → ℝ) (mono : Increasing f) (unq : Unique f)
    (apart : Apart f) (no : NoFive f) (r s t u : ℕ) (D : Distinct r s t u)
    (e0 : option f 4 2)
    (e1 : option f r 0)
    (e2 : option f s 1)
    (e3 : option f t 3)
    (e4 : option f u 4) : False := by
  unfold Distinct at D
  simp only [option] at e0 e1 e2 e3 e4
  have h024_037 := mono 0 2 4 0 3 t (by omega)
  exact (ne_of_lt (Eq.trans_lt (Eq.symm e0) h024_037) (Eq.symm e3))

set_option maxHeartbeats 3000000 in
private theorem branch3 (f : ℕ → ℕ → ℕ → ℝ) (mono : Increasing f) (unq : Unique f)
    (apart : Apart f) (no : NoFive f) (r s t u : ℕ) (D : Distinct r s t u)
    (e0 : option f 4 3)
    (e1 : option f r 0)
    (e2 : option f s 1)
    (e3 : option f t 2)
    (e4 : option f u 4) : False := by
  unfold Distinct at D
  simp only [option] at e0 e1 e2 e3 e4
  have c01246 := collisions f mono no 0 1 2 4 s (by omega)
  have c01245 := collisions f mono no 0 1 2 4 r (by omega)
  have c01345 := collisions f mono no 0 1 3 4 r (by omega)
  have c02346 := collisions f mono no 0 2 3 4 s (by omega)
  have h024_027 := mono 0 2 4 0 2 t (by omega)
  have h123_124 := mono 1 2 3 1 2 4 (by omega)
  have h023_024 := mono 0 2 3 0 2 4 (by omega)
  have h023_124 := mono 0 2 3 1 2 4 (by omega)
  have h023_034 := mono 0 2 3 0 3 4 (by omega)
  have h023_134 := mono 0 2 3 1 3 4 (by omega)
  have h035_045 := mono 0 3 r 0 4 r (by omega)
  have h124_134 := mono 1 2 4 1 3 4 (by omega)
  have h124_135 := mono 1 2 4 1 3 r (by omega)
  have h016_026 := mono 0 1 s 0 2 s (by omega)
  have h026_046 := mono 0 2 s 0 4 s (by omega)
  have h124_234 := mono 1 2 4 2 3 4 (by omega)
  have h036_046 := mono 0 3 s 0 4 s (by omega)
  have h124_236 := mono 1 2 4 2 3 s (by omega)
  have u041235 := unq 0 1 2 4 3 r (by omega)
  simp [placed,show ¬ r < 0 by omega,show ¬ r < 4 by omega,show ¬ r < 1 by omega,show ¬ r < 2 by omega] at u041235
  have u041236 := unq 0 1 2 4 3 s (by omega)
  simp [placed,show ¬ s < 0 by omega,show ¬ s < 4 by omega,show ¬ s < 1 by omega,show ¬ s < 2 by omega] at u041236
  exact (split5 c01246
    (fun e => (ne_of_lt (LT.lt.trans_eq (LT.lt.trans_eq h024_027 e3) (Eq.symm e2)) (Eq.symm e)))
    (fun e => (ne_of_lt (Eq.trans_lt e2 h123_124) e))
    (fun e5 => (split5 c01245
      (fun e => (ne_of_lt (Eq.trans_lt e1 h023_024) e))
      (fun e => (ne_of_lt (Eq.trans_lt e1 h023_124) e))
      (fun e => (apart 0 2 r s (by omega) (Eq.trans e (Eq.symm e5))))
      (fun e6 => (split5 c01345
        (fun e => (ne_of_lt (Eq.trans_lt e1 h023_034) e))
        (fun e => (ne_of_lt (Eq.trans_lt e1 h023_134) e))
        (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h035_045 e6) h124_134) e))
        (fun e => (ne_of_lt (Eq.trans_lt e6 h124_134) e))
        (fun e => (ne_of_lt (Eq.trans_lt e6 h124_135) e))))
      (fun e => (u041235 e0 e))))
    (fun e5 => (split5 c02346
      (fun e => (ne_of_lt (Eq.trans_lt (Eq.trans e0 (Eq.symm e2)) h016_026) (Eq.symm e)))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h026_046 e5) h124_234) e))
      (fun e => (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h036_046 e5) h124_234) e))
      (fun e => (ne_of_lt (Eq.trans_lt e5 h124_234) e))
      (fun e => (ne_of_lt (Eq.trans_lt e5 h124_236) e))))
    (fun e => (u041236 e0 e)))

set_option maxHeartbeats 3000000 in
private theorem branch4 (f : ℕ → ℕ → ℕ → ℝ) (mono : Increasing f) (unq : Unique f)
    (apart : Apart f) (no : NoFive f) (r s t u : ℕ) (D : Distinct r s t u)
    (e0 : option f 4 4)
    (e1 : option f r 0)
    (e2 : option f s 1)
    (e3 : option f t 2)
    (e4 : option f u 3) : False := by
  unfold Distinct at D
  simp only [option] at e0 e1 e2 e3 e4
  have h123_124 := mono 1 2 3 1 2 4 (by omega)
  have h034_038 := mono 0 3 4 0 3 u (by omega)
  exact (ne_of_lt (LT.lt.trans (LT.lt.trans_eq h123_124 (Eq.symm e0)) h034_038) (Eq.symm e4))
set_option maxHeartbeats 2600000 in
theorem nine (f : ℕ → ℕ → ℕ → ℝ) (mono : Increasing f) (unq : Unique f)
    (apart : Apart f) :
    ∃ a b c d e : ℕ, (a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < 9 ∧ d < 5) ∧
      (Labels f a b c d e).Nodup := by
  by_contra no
  have each : ∀ i : Fin 5, ∃ k : Fin 5, option f (i.val+4) k.val := by
    intro i
    rcases collisions f mono no 0 1 2 3 (i.val+4) (by omega) with h|h|h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
  choose g hg using each
  have inj : Function.Injective g := by
    intro i j he
    by_contra ij
    have A := hg i
    have B := hg j
    rw [he] at A
    generalize g j = k at A B
    have diff : i.val+4 ≠ j.val+4 := by omega
    fin_cases k
    · exact apart 0 1 (i.val+4) (j.val+4) (by omega)
        ((show f 0 1 (i.val+4) = f 0 2 3 from A).trans (Eq.symm B))
    · exact apart 0 1 (i.val+4) (j.val+4) (by omega)
        ((show f 0 1 (i.val+4) = f 1 2 3 from A).trans (Eq.symm B))
    · exact apart 0 2 (i.val+4) (j.val+4) (by omega)
        ((show f 0 2 (i.val+4) = f 1 2 3 from A).trans (Eq.symm B))
    · exact apart 0 3 (i.val+4) (j.val+4) (by omega)
        ((show f 0 3 (i.val+4) = f 1 2 3 from A).trans (Eq.symm B))
    · have z := unq 0 1 2 3 (i.val+4) (j.val+4) (by omega)
      simp [placed,show ¬ i.val+4 < 3 by omega,show ¬ j.val+4 < 3 by omega,
        show ¬ i.val+4 < 2 by omega,show ¬ j.val+4 < 2 by omega,
        show ¬ i.val+4 < 1 by omega,show ¬ j.val+4 < 1 by omega] at z
      exact z A B
  let e := Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj)
  let w : Fin 5 → ℕ := fun i => (e.symm i).val + 4
  have hit : ∀ i : Fin 5, option f (w i) i.val := by
    intro i
    have z := hg (e.symm i)
    rw [show g (e.symm i) = i from e.apply_symm_apply i] at z
    exact z
  have wi : Function.Injective w := by
    intro i j h
    exact e.symm.injective (Fin.ext (Nat.add_right_cancel h))
  have bounds (i : Fin 5) : 4 ≤ w i ∧ w i < 9 := by unfold w;omega
  have occ : ∃ i, w i = 4 := ⟨e 0,by simp [w]⟩
  obtain ⟨i,hi⟩ := occ
  have b0 := bounds 0
  have h0 : option f (w 0) 0 := hit 0
  have b1 := bounds 1
  have h1 : option f (w 1) 1 := hit 1
  have b2 := bounds 2
  have h2 : option f (w 2) 2 := hit 2
  have b3 := bounds 3
  have h3 : option f (w 3) 3 := hit 3
  have b4 := bounds 4
  have h4 : option f (w 4) 4 := hit 4
  have d01 : w 0 ≠ w 1 := wi.ne (by decide)
  have d02 : w 0 ≠ w 2 := wi.ne (by decide)
  have d03 : w 0 ≠ w 3 := wi.ne (by decide)
  have d04 : w 0 ≠ w 4 := wi.ne (by decide)
  have d12 : w 1 ≠ w 2 := wi.ne (by decide)
  have d13 : w 1 ≠ w 3 := wi.ne (by decide)
  have d14 : w 1 ≠ w 4 := wi.ne (by decide)
  have d23 : w 2 ≠ w 3 := wi.ne (by decide)
  have d24 : w 2 ≠ w 4 := wi.ne (by decide)
  have d34 : w 3 ≠ w 4 := wi.ne (by decide)
  fin_cases i
  · change w 0 = 4 at hi
    rw [hi] at h0
    exact branch0 f mono unq apart no (w 1) (w 2) (w 3) (w 4)
      (by unfold Distinct;omega) h0 h1 h2 h3 h4
  · change w 1 = 4 at hi
    rw [hi] at h1
    exact branch1 f mono unq apart no (w 0) (w 2) (w 3) (w 4)
      (by unfold Distinct;omega) h1 h0 h2 h3 h4
  · change w 2 = 4 at hi
    rw [hi] at h2
    exact branch2 f mono unq apart no (w 0) (w 1) (w 3) (w 4)
      (by unfold Distinct;omega) h2 h0 h1 h3 h4
  · change w 3 = 4 at hi
    rw [hi] at h3
    exact branch3 f mono unq apart no (w 0) (w 1) (w 2) (w 4)
      (by unfold Distinct;omega) h3 h0 h1 h2 h4
  · change w 4 = 4 at hi
    rw [hi] at h4
    exact branch4 f mono unq apart no (w 0) (w 1) (w 2) (w 3)
      (by unfold Distinct;omega) h4 h0 h1 h2 h3
end LowNine

/- The decreasing interval, where every quartet with three low indices has product below 1. -/
namespace HyperbolaEight
lemma down4 {x u y z : ℝ} (xp : 0 < x) (yp : 0 < y) (zp : 0 < z) (hu : x < u)
    (h : x*u*y*z < 1) : -score x y z < -score u y z := by
  have up : 0 < u := xp.trans hu
  have D : score u y z - score x y z =
      (u-x)*(1+y*z)*(x*u*y*z-1)/(x*u*y*z) := by
    unfold score
    field_simp
    ring
  apply neg_lt_neg
  apply sub_pos.mp
  rw [← neg_sub, D, ← neg_div, ← mul_neg,neg_sub]
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr hu) (by positivity)) (sub_pos.mpr h)) (by positivity)


set_option maxHeartbeats 1200000 in
lemma low_order (q : ℕ → ℝ) (pos : ∀ i < 9, 0 < q i)
    (lt : ∀ i j, i < j → j < 9 → q i < q j)
    (start : q 2*q 3*q 4*q 8 < 1) :
    LowNine.Increasing (fun i j k => -score (q i) (q j) (q k)) := by
  have wk : ∀ i j, i ≤ j → j < 9 → q i ≤ q j := by
    intro i j h hj
    rcases h.eq_or_lt with rfl|h
    · exact le_rfl
    · exact (lt i j h hj).le
  have four : ∀ i j k l, i < j → j < k → k < l → l < 9 → k < 5 → q i*q j*q k*q l < 1 := by
    intro i j k l a b c d hk
    have pi := pos i (by omega)
    have pj := pos j (by omega)
    have pk := pos k (by omega)
    have pl := pos l d
    have p2 := pos 2 (by decide)
    have p3 := pos 3 (by decide)
    have p4 := pos 4 (by decide)
    apply lt_of_le_of_lt _ start
    exact mul_le_mul (mul_le_mul (mul_le_mul (wk i 2 (by omega) (by decide))
      (wk j 3 (by omega) (by decide)) pj.le p2.le)
      (wk k 4 (by omega) (by decide)) pk.le (mul_pos p2 p3).le)
      (wk l 8 (by omega) (by decide)) pl.le (mul_pos (mul_pos p2 p3) p4).le
  intro a b c d e g H
  have A : c = g ∨ -score (q a) (q b) (q c) < -score (q a) (q b) (q g) := by
    rcases eq_or_ne c g with h|h
    · exact Or.inl h
    right
    rw [← rotate (q c) (q a) (q b),← rotate (q g) (q a) (q b)]
    apply down4 (pos _ (by omega)) (pos _ (by omega)) (pos _ (by omega))
      (lt c g (by omega) (by omega))
    convert four a b c g (by omega) (by omega) (by omega) (by omega)  (by omega) using 1
    ring
  have B : b = e ∨ -score (q a) (q b) (q g) < -score (q a) (q e) (q g) := by
    rcases eq_or_ne b e with h|h
    · exact Or.inl h
    right
    rw [rotate (q a) (q b) (q g),rotate (q a) (q e) (q g)]
    apply down4 (pos _ (by omega)) (pos _ (by omega)) (pos _ (by omega))
      (lt b e (by omega) (by omega))
    convert four a b e g (by omega) (by omega) (by omega) (by omega)  (by omega) using 1
    ring
  have C : a = d ∨ -score (q a) (q e) (q g) < -score (q d) (q e) (q g) := by
    rcases eq_or_ne a d with h|h
    · exact Or.inl h
    exact Or.inr (down4 (pos _ (by omega)) (pos _ (by omega)) (pos _ (by omega))
      (lt a d (by omega) (by omega)) (four a d e g (by omega) (by omega) (by omega) (by omega) (by omega) ))
  rcases A with rfl|A <;> rcases B with rfl|B <;> rcases C with rfl|C
  · omega
  all_goals first | assumption | exact A.trans B | exact A.trans C | exact B.trans C | exact (A.trans B).trans C

lemma lowPlaced (q : ℕ → ℝ) (i j a : ℕ) :
    LowNine.placed (fun i j k => -score (q i) (q j) (q k)) i j a =
      -score (q i) (q j) (q a) := by
  unfold LowNine.placed
  split_ifs
  · exact congrArg Neg.neg (rotate _ _ _)
  · change -score (q i) (q a) (q j) = -score (q i) (q j) (q a)
    apply congrArg Neg.neg
    unfold score
    congr 1 <;> ring
  · rfl

lemma lowUnique (q : ℕ → ℝ) (hp : ∀ i < 9, 0 < q i)
    (lt : ∀ i j, i < j → j < 9 → q i < q j) :
    LowNine.Unique (fun i j k => -score (q i) (q j) (q k)) := by
  intro i j k l a b h ea eb
  simp only [lowPlaced,neg_inj] at ea eb
  have ne : q a ≠ q b := by
    rcases lt_or_gt_of_ne (show a ≠ b by omega) with r|r
    · exact (lt _ _ r (by omega)).ne
    · exact (lt _ _ r (by omega)).ne'
  exact balance (hp i (by omega)) (hp l (by omega)) (hp j (by omega)) (hp k (by omega))
    (hp a (by omega)) (hp b (by omega)) (lt _ _ (by omega) (by omega))
    (lt _ _ (by omega) (by omega)) ne ea eb


end HyperbolaEight

/- The transition between the two monotonicity regimes. -/
open Finset EuclideanGeometry Erdos827
open scoped Classical
namespace HyperbolaEight

lemma quad_up {a b c d : ℝ} (pa : 0 < a) (ab : a < b) (bc : b < c) (cd : c < d)
    (h : 1 < a*b*c*d) : score a b c < score a b d ∧
    score a b d < score a c d ∧ score a c d < score b c d := by
  have pb := pa.trans ab
  have pc := pb.trans bc
  have pd := pc.trans cd
  refine ⟨?_,?_,?_⟩
  · rw [← rotate c a b,← rotate d a b]
    exact step4 pc pa pb cd (by convert h using 1;ring)
  · rw [rotate a b d,rotate a c d]
    exact step4 pb pd pa bc (by convert h using 1;ring)
  · exact step4 pa pc pd ab h

lemma quad_down {a b c d : ℝ} (pa : 0 < a) (ab : a < b) (bc : b < c) (cd : c < d)
    (h : a*b*c*d < 1) : score a b d < score a b c ∧
    score a c d < score a b d ∧ score b c d < score a c d := by
  have pb := pa.trans ab
  have pc := pb.trans bc
  have pd := pc.trans cd
  refine ⟨?_,?_,?_⟩
  · rw [← rotate c a b,← rotate d a b]
    exact neg_lt_neg_iff.mp (down4 pc pa pb cd (by convert h using 1;ring))
  · rw [rotate a b d,rotate a c d]
    exact neg_lt_neg_iff.mp (down4 pb pd pa bc (by convert h using 1;ring))
  · exact neg_lt_neg_iff.mp (down4 pa pc pd ab h)

set_option maxHeartbeats 1500000 in
lemma crossing {a b c d e : ℝ} (pa : 0 < a) (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (lo : a*b*c*d < 1) (hi : 1 < a*b*c*e) (dif : score a d e ≠ score b c e) :
    [score a b c, score a b d, score a b e, score a c d, score a c e, score a d e, score b c d, score b c e, score b d e, score c d e].Nodup := by
  have pb := pa.trans ab
  have pc := pb.trans bc
  have pd := pc.trans cd
  have pe := pd.trans de
  have x : 1 < a*b*d*e := hi.trans (by gcongr)
  have y : 1 < a*c*d*e := x.trans (by gcongr)
  have z : 1 < b*c*d*e := y.trans (by gcongr)
  obtain ⟨h00,h01,h02⟩ := quad_down pa ab bc cd lo
  obtain ⟨h10,h11,h12⟩ := quad_up pa ab bc (cd.trans de) hi
  obtain ⟨h20,h21,h22⟩ := quad_up pa ab (bc.trans cd) de x
  obtain ⟨h30,h31,h32⟩ := quad_up pa (ab.trans bc) cd de y
  obtain ⟨h40,h41,h42⟩ := quad_up pb bc cd de z
  have n01 : score a b c ≠ score a b d := (ne_of_lt h00).symm
  have n02 : score a b c ≠ score a b e := (ne_of_lt h10)
  have n03 : score a b c ≠ score a c d := (ne_of_lt (LT.lt.trans h01 h00)).symm
  have n04 : score a b c ≠ score a c e := (ne_of_lt (LT.lt.trans h10 h11))
  have n05 : score a b c ≠ score a d e := (ne_of_lt (LT.lt.trans h10 h21))
  have n06 : score a b c ≠ score b c d := (ne_of_lt (LT.lt.trans (LT.lt.trans h02 h01) h00)).symm
  have n07 : score a b c ≠ score b c e := (ne_of_lt (LT.lt.trans (LT.lt.trans h10 h11) h12))
  have n08 : score a b c ≠ score b d e := (ne_of_lt (LT.lt.trans (LT.lt.trans h10 h21) h22))
  have n09 : score a b c ≠ score c d e := (ne_of_lt (LT.lt.trans (LT.lt.trans h10 h21) h32))
  have n12 : score a b d ≠ score a b e := (ne_of_lt h20)
  have n13 : score a b d ≠ score a c d := (ne_of_lt h01).symm
  have n14 : score a b d ≠ score a c e := (ne_of_lt (LT.lt.trans h20 h11))
  have n15 : score a b d ≠ score a d e := (ne_of_lt (LT.lt.trans h20 h21))
  have n16 : score a b d ≠ score b c d := (ne_of_lt (LT.lt.trans h02 h01)).symm
  have n17 : score a b d ≠ score b c e := (ne_of_lt (LT.lt.trans (LT.lt.trans h20 h11) h12))
  have n18 : score a b d ≠ score b d e := (ne_of_lt (LT.lt.trans (LT.lt.trans h20 h21) h22))
  have n19 : score a b d ≠ score c d e := (ne_of_lt (LT.lt.trans (LT.lt.trans h20 h21) h32))
  have n23 : score a b e ≠ score a c d := (ne_of_lt (LT.lt.trans h01 h20)).symm
  have n24 : score a b e ≠ score a c e := (ne_of_lt h11)
  have n25 : score a b e ≠ score a d e := (ne_of_lt h21)
  have n26 : score a b e ≠ score b c d := (ne_of_lt (LT.lt.trans (LT.lt.trans h02 h01) h20)).symm
  have n27 : score a b e ≠ score b c e := (ne_of_lt (LT.lt.trans h11 h12))
  have n28 : score a b e ≠ score b d e := (ne_of_lt (LT.lt.trans h21 h22))
  have n29 : score a b e ≠ score c d e := (ne_of_lt (LT.lt.trans h21 h32))
  have n34 : score a c d ≠ score a c e := (ne_of_lt h30)
  have n35 : score a c d ≠ score a d e := (ne_of_lt (LT.lt.trans h30 h31))
  have n36 : score a c d ≠ score b c d := (ne_of_lt h02).symm
  have n37 : score a c d ≠ score b c e := (ne_of_lt (LT.lt.trans h30 h12))
  have n38 : score a c d ≠ score b d e := (ne_of_lt (LT.lt.trans (LT.lt.trans h30 h12) h41))
  have n39 : score a c d ≠ score c d e := (ne_of_lt (LT.lt.trans (LT.lt.trans h30 h31) h32))
  have n45 : score a c e ≠ score a d e := (ne_of_lt h31)
  have n46 : score a c e ≠ score b c d := (ne_of_lt (LT.lt.trans h02 h30)).symm
  have n47 : score a c e ≠ score b c e := (ne_of_lt h12)
  have n48 : score a c e ≠ score b d e := (ne_of_lt (LT.lt.trans h12 h41))
  have n49 : score a c e ≠ score c d e := (ne_of_lt (LT.lt.trans h31 h32))
  have n56 : score a d e ≠ score b c d := (ne_of_lt (LT.lt.trans (LT.lt.trans h02 h30) h31)).symm
  have n57 : score a d e ≠ score b c e := dif
  have n58 : score a d e ≠ score b d e := (ne_of_lt h22)
  have n59 : score a d e ≠ score c d e := (ne_of_lt h32)
  have n67 : score b c d ≠ score b c e := (ne_of_lt h40)
  have n68 : score b c d ≠ score b d e := (ne_of_lt (LT.lt.trans h40 h41))
  have n69 : score b c d ≠ score c d e := (ne_of_lt (LT.lt.trans (LT.lt.trans h40 h41) h42))
  have n78 : score b c e ≠ score b d e := (ne_of_lt h41)
  have n79 : score b c e ≠ score c d e := (ne_of_lt (LT.lt.trans h41 h42))
  have n89 : score b d e ≠ score c d e := (ne_of_lt h42)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true,
    not_or, List.nodup_nil, and_true]
  repeat' first | constructor | assumption

set_option maxHeartbeats 1500000 in
lemma of_nine {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (p : ℕ → ℝ²) (sel : ∀ i < 9, p i ∈ X)
    (inj : ∀ i j, i < j → j < 9 → p i ≠ p j)
    (f : ℕ → ℕ → ℕ → ℝ) (good : ∃ a b c d e : ℕ, (a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < 9) ∧ (OrderedSeven.Labels f a b c d e).Nodup) (val : ℝ → ℝ)
    (spec : ∀ i j k, i < j → j < k → k < 9 → ∀ r,
      OnCircleOfRadius {p i,p j,p k} r → f i j k = val r) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  obtain ⟨a,b,c,d,e,hab,hgood⟩ := good
  obtain ⟨col,track,-⟩ := OMA.CircumradiusOverlap.radius_coloring X gp
  let Y : Finset ℝ² := {p a,p b,p c,p d,p e}
  have yx : Y ⊆ X := by
    intro x hx
    simp only [Y, mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> apply sel <;> omega
  have y5 : Y.card = 5 := by
    have hab0 := inj a b (by omega) (by omega)
    have hac0 := inj a c (by omega) (by omega)
    have had0 := inj a d (by omega) (by omega)
    have hae0 := inj a e (by omega) (by omega)
    have hbc0 := inj b c (by omega) (by omega)
    have hbd0 := inj b d (by omega) (by omega)
    have hbe0 := inj b e (by omega) (by omega)
    have hcd0 := inj c d (by omega) (by omega)
    have hce0 := inj c e (by omega) (by omega)
    have hde0 := inj d e (by omega) (by omega)
    simp [Y, hab0,hac0,had0,hae0,hbc0,hbd0,hbe0,hcd0,hce0,hde0]
  let g : Finset ℝ² → ℝ := fun T => val (col T)
  have member (i j k : ℕ) (h : i < j ∧ j < k ∧ k < 9 ∧ p i ∈ Y ∧ p j ∈ Y ∧ p k ∈ Y) :
      f i j k ∈ (Y.powersetCard 3).image g := by
    have sub : ({p i,p j,p k} : Finset ℝ²) ⊆ Y := by
      exact insert_subset h.2.2.2.1 (insert_subset h.2.2.2.2.1 (singleton_subset_iff.mpr h.2.2.2.2.2))
    have sz : ({p i,p j,p k} : Finset ℝ²).card = 3 :=
      card_eq_three.mpr ⟨_,_,_,inj i j (by omega) (by omega),inj i k (by omega) (by omega),
        inj j k (by omega) (by omega),rfl⟩
    refine mem_image.mpr ⟨_,mem_powersetCard.mpr ⟨sub,sz⟩,?_⟩
    exact (spec i j k h.1 h.2.1 h.2.2.1 _ ((track _ (sub.trans yx) sz _).mp rfl)).symm
  have sub : (OrderedSeven.Labels f a b c d e).toFinset ⊆ (Y.powersetCard 3).image g := by
    intro u hu
    simp only [List.mem_toFinset, OrderedSeven.Labels, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact member a b c (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member a b d (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member a b e (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member a c d (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member a c e (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member a d e (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member b c d (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member b c e (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member b d e (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
    · exact member c d e (by refine ⟨by omega,by omega,by omega,?_⟩; simp [Y])
  have size := card_le_card sub
  rw [List.toFinset_card_of_nodup hgood] at size
  have ninj : Set.InjOn g (Y.powersetCard 3 : Set (Finset ℝ²)) := by
    apply card_image_iff.mp
    apply le_antisymm card_image_le
    rw [card_powersetCard, y5]
    exact size
  refine ⟨Y,yx,y5,?_⟩
  intro T ty U uy t3 u3 diff r hr hs
  apply diff
  exact ninj (mem_powersetCard.mpr ⟨ty,t3⟩) (mem_powersetCard.mpr ⟨uy,u3⟩)
    (congrArg val (((track T (ty.trans yx) t3 r).mpr hr).trans
      ((track U (uy.trans yx) u3 r).mpr hs).symm))


end HyperbolaEight

/- Nine distinct parameters on the two branches, provided no pair of completions tie. -/
open Finset EuclideanGeometry Erdos827
open scoped Classical
namespace HyperbolaEight

lemma at_one {a b c d : ℝ} (pa : 0 < a) (pb : 0 < b) (pc : 0 < c) (pd : 0 < d)
    (h : a*b*c*d = 1) : score a b c = score a b d := by
  have D : score a b d - score a b c =
      (d-c)*(1+a*b)*(a*b*c*d-1)/(a*b*c*d) := by
    unfold score
    field_simp
    ring
  rw [h,sub_self,mul_zero,zero_div] at D
  exact (sub_eq_zero.mp D).symm

set_option maxHeartbeats 2000000 in
theorem nine_scores (q : ℕ → ℝ) (pos : ∀ i < 9, 0 < q i)
    (lt : ∀ i j, i < j → j < 9 → q i < q j)
    (sep : ∀ i j k l : ℕ, (i < j ∧ j < 9 ∧ k < 9 ∧ l < 9 ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) →
      score (q i) (q j) (q k) ≠ score (q i) (q j) (q l)) :
    ∃ a b c d e : ℕ, (a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < 9) ∧
      (OrderedSeven.Labels (fun i j k => score (q i) (q j) (q k)) a b c d e).Nodup := by
  have nn : ∀ l : ℕ, 4 < l → l < 9 → q 2*q 3*q 4*q l ≠ 1 := by
    intro l hl h9 h
    exact sep 2 3 4 l (by omega) (at_one (pos _ (by decide)) (pos _ (by decide))
      (pos _ (by decide)) (pos l h9) h)
  rcases lt_or_gt_of_ne (nn 8 (by decide) (by decide)) with low|high
  · have apart : LowNine.Apart (fun i j k => -score (q i) (q j) (q k)) := by
      intro a b i j h
      exact fun eq => sep a b i j (by omega) (neg_inj.mp eq)
    obtain ⟨a,b,c,d,e,h,none⟩ := LowNine.nine _ (low_order q pos lt low) (lowUnique q pos lt) apart
    refine ⟨a,b,c,d,e,by omega,?_⟩
    simp only [LowNine.Labels,OrderedSeven.Labels,List.nodup_cons,List.mem_cons,
      List.not_mem_nil,neg_inj] at none ⊢
    exact none
  · rcases lt_or_gt_of_ne (nn 6 (by decide) (by decide)) with small|large
    · have p2 := pos 2 (by decide)
      have p3 := pos 3 (by decide)
      have p4 := pos 4 (by decide)
      have s : q 2*q 3*q 4*q 5 < 1 :=
        (mul_lt_mul_of_pos_left (lt 5 6 (by decide) (by decide)) (by positivity : 0 < q 2*q 3*q 4)).trans small
      have cases : score (q 2) (q 5) (q 8) ≠ score (q 3) (q 4) (q 8) ∨
          score (q 2) (q 6) (q 8) ≠ score (q 3) (q 4) (q 8) := by
        by_contra! he
        apply sep 2 8 5 6 (by decide)
        have swap (a b c : ℝ) : score a b c = score a c b := by
          unfold score
          congr 1 <;> ring
        rw [swap (q 2) (q 8) (q 5), swap (q 2) (q 8) (q 6),he.1,he.2]
      rcases cases with h|h
      · exact ⟨2,3,4,5,8,by decide,crossing p2 (lt 2 3 (by decide) (by decide))
          (lt 3 4 (by decide) (by decide)) (lt 4 5 (by decide) (by decide))
          (lt 5 8 (by decide) (by decide)) s high h⟩
      · exact ⟨2,3,4,6,8,by decide,crossing p2 (lt 2 3 (by decide) (by decide))
          (lt 3 4 (by decide) (by decide)) (lt 4 6 (by decide) (by decide))
          (lt 6 8 (by decide) (by decide)) small high h⟩
    · let v := fun i : ℕ => q (i+2)
      have vp : ∀ i < 7, 0 < v i := fun i hi => pos (i+2) (by omega)
      have vl : ∀ i j, i < j → j < 7 → v i < v j :=
        fun i j h hj => lt (i+2) (j+2) (by omega) (by omega)
      obtain ⟨a,b,c,d,e,h,good⟩ := OrderedSeven.seven _ (increasing7 v vp vl large) (unique7 v vp vl)
      exact ⟨a+2,b+2,c+2,d+2,e+2,by omega,good⟩

end HyperbolaEight

/- Squared coordinates occur at most twice. Two different squared coordinates
cannot give the same circle radius over a fixed chord when the image is nearly full. -/
open Finset EuclideanGeometry Erdos827
open scoped Classical
namespace HyperbolaEight

lemma from_image (T : Finset ℝ²) (v : ℝ² → ℝ) {n : ℕ} (big : n ≤ (T.image v).card) :
    ∃ p : ℕ → ℝ², (∀ i < n, p i ∈ T) ∧ (∀ i j, i < j → j < n → v (p i) < v (p j)) := by
  obtain ⟨W,ws,wc⟩ := exists_subset_card_eq big
  have pre : ∀ i : Fin n, ∃ x ∈ T, v x = W.orderEmbOfFin wc i :=
    fun i => mem_image.mp (ws (W.orderEmbOfFin_mem wc i))
  choose b bt bv using pre
  let p : ℕ → ℝ² := fun i => if h : i < n then b ⟨i,h⟩ else 0
  refine ⟨p,fun i h => by simpa [p,h] using bt ⟨i,h⟩,?_⟩
  intro i j ij jn
  have ilt := ij.trans jn
  change v (p i) < v (p j)
  simp only [p, dif_pos ilt, dif_pos jn, bv]
  exact (W.orderEmbOfFin wc).strictMono (show (⟨i,ilt⟩ : Fin n) < ⟨j,jn⟩ from ij)





lemma fiber_size {S : Finset ℝ²} (u : ℝ² → ℝ) (inj : Set.InjOn u (S : Set ℝ²))
    (A : Finset ℝ²) (sub : A ⊆ S) :
    A.card ≤ 2*(A.image (fun p => u p ^ 2)).card := by
  let v := fun p => u p ^ 2
  have bound (t : ℝ) : (A.filter (fun p => v p = t)).card ≤ 2 := by
    let F := A.filter (fun p => v p = t)
    by_cases empty : F.Nonempty
    · obtain ⟨x,hx⟩ := empty
      have iter : F.image u ⊆ ({u x,-u x} : Finset ℝ) := by
        intro y hy
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
        have e : u z ^ 2 = u x ^ 2 := (mem_filter.mp hz).2.trans (mem_filter.mp hx).2.symm
        simpa only [mem_insert,mem_singleton] using sq_eq_sq_iff_eq_or_eq_neg.mp e
      have I : Set.InjOn u (F : Set ℝ²) :=
        fun _ ha _ hb => inj (sub (mem_filter.mp ha).1) (sub (mem_filter.mp hb).1)
      have r := card_le_card iter
      rw [card_image_of_injOn I] at r
      exact r.trans (by simpa using card_insert_le (u x) ({-u x} : Finset ℝ))
    · have h : F = ∅ := not_nonempty_iff_eq_empty.mp empty
      change F.card ≤ 2
      rw [h,card_empty];decide
  have cov : A ⊆ (A.image v).biUnion (fun t => A.filter (fun x => v x = t)) := by
    intro x hx
    exact mem_biUnion.mpr ⟨v x,mem_image_of_mem v hx,mem_filter.mpr ⟨hx,rfl⟩⟩
  refine (card_le_card cov).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _t ∈ A.image v, 2 := sum_le_sum (fun t _ => bound t)
    _ = _ := by rw [sum_const,smul_eq_mul,Nat.mul_comm]

set_option maxHeartbeats 1600000 in
lemma ten_image {X S : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (sx : S ⊆ X) (u v : ℝ² → ℝ) (card : 10 ≤ (S.image (fun p => u p ^ 2)).card) {A : ℝ} (_pos : 0 < A)
    (hyp : ∀ x ∈ S, u x * v x = 1)
    (iso : ∀ x y : ℝ², (u x-u y)^2+(v x-v y)^2 = A*dist x y^2) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  have inv : ∀ x ∈ S, (u x)⁻¹ = v x := fun x hx => inv_eq_of_mul_eq_one_right (hyp x hx)
  obtain ⟨p,ps,lt⟩ := from_image S (fun p => u p ^ 2) card
  let q := fun i => (u (p i))^2
  have un : ∀ i < 10, u (p i) ≠ 0 := fun i hi => left_ne_zero_of_mul ((hyp _ (ps i hi)).trans_ne one_ne_zero)
  have qp : ∀ i < 10, 0 < q i := fun i h => sq_pos_of_ne_zero (un i h)
  have eqv : ∀ i < 10, (v (p i))^2 = (q i)⁻¹ := by
    intro i hi
    rw [← inv _ (ps i hi),inv_pow]
  by_cases high : 1 < q 3*q 4*q 5*q 7
  · refine selected7 gp (fun i => p (i+3)) (fun i h => sx (ps _ (by omega))) u A
      (fun i h => un _ (by omega)) (fun i j ij j8 => lt _ _ (by omega) (by omega)) high ?_
    intro z
    refine ⟨u z,v z,?_⟩
    intro i hi
    unfold gap
    rw [inv _ (ps (i+3) (by omega)),iso]
  · have low : q 2*q 4*q 5*q 6 < 1 := by
      have h : q 2 < q 3 := lt _ _ (by decide) (by decide)
      have h' : q 6 < q 7 := lt _ _ (by decide) (by decide)
      have z := mul_pos (qp 4 (by decide)) (qp 5 (by decide))
      have a := mul_lt_mul_of_pos_right h (mul_pos z (qp 6 (by decide)))
      have b := mul_lt_mul_of_pos_left h' (mul_pos (qp 3 (by decide)) z)
      linarith
    refine selected7 gp (fun i => p (6-i)) (fun i h => sx (ps _ (by omega))) v A
      (fun i h => right_ne_zero_of_mul ((hyp _ (ps (6-i) (by omega))).trans_ne one_ne_zero)) ?_ ?_ ?_
    · intro i j ij j8
      rw [eqv _ (by omega),eqv _ (by omega)]
      exact (inv_lt_inv₀ (qp _ (by omega)) (qp _ (by omega))).mpr
        (lt (6-j) (6-i) (by omega) (by omega))
    · change 1 < (v (p 6))^2*(v (p 5))^2*(v (p 4))^2*(v (p 2))^2
      rw [eqv 6 (by decide),eqv 5 (by decide),eqv 4 (by decide),eqv 2 (by decide),
        ← mul_inv_rev,← mul_inv_rev,← mul_inv_rev,← mul_assoc,← mul_assoc]
      have zp := mul_pos (mul_pos (mul_pos (qp 2 (by decide)) (qp 4 (by decide))) (qp 5 (by decide))) (qp 6 (by decide))
      exact (one_lt_inv₀ zp).mpr low
    · intro z
      refine ⟨v z,u z,?_⟩
      intro i hi
      unfold gap
      rw [← inv _ (ps (6-i) (by omega)),inv_inv,inv _ (ps (6-i) (by omega)),add_comm,iso]


end HyperbolaEight

/- At most two completions of a chord force separation in the nine-value case. -/
open Finset EuclideanGeometry Erdos827
open scoped Classical
namespace HyperbolaEight

set_option maxHeartbeats 1800000 in
lemma no_tie {X S : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (sx : S ⊆ X) (card : 17 ≤ S.card) (u : ℝ² → ℝ) (inj : Set.InjOn u (S : Set ℝ²))
    (small : (S.image (fun p => u p ^ 2)).card ≤ 9)
    (A : ℝ) (pos : 0 < A)
    (spec : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      x ≠ y → x ≠ z → y ≠ z → ∀ r, OnCircleOfRadius {x,y,z} r →
        score (u x ^ 2) (u y ^ 2) (u z ^ 2) = 4*(A*r^2))
    (x y : ℝ²) (hx : x ∈ S) (hy : y ∈ S) (xy : x ≠ y)
    (p q : ℝ) (hp : p ∈ S.image (fun z => u z^2)) (hq : q ∈ S.image (fun z => u z^2))
    (xp : u x^2 ≠ p) (xq : u x^2 ≠ q) (yp : u y^2 ≠ p) (yq : u y^2 ≠ q)
    (pq : p ≠ q) : score (u x^2) (u y^2) p ≠ score (u x^2) (u y^2) q := by
  intro tie
  let V := fun w => u w ^ 2
  let E := S.filter (fun w => V w = p ∨ V w = q)
  let R := S \ E
  have rest : R.image V ⊆ S.image V \ {p,q} := by
    intro t ht
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
    obtain ⟨ws,ne⟩ := mem_sdiff.mp hw
    exact mem_sdiff.mpr ⟨mem_image_of_mem V ws,fun h =>
      ne (mem_filter.mpr ⟨ws,by simpa only [mem_insert,mem_singleton] using h⟩)⟩
  have rr := card_le_card rest
  have pair : ({p,q} : Finset ℝ) ⊆ S.image V := insert_subset hp (singleton_subset_iff.mpr hq)
  rw [card_sdiff_of_subset pair,card_pair pq] at rr
  have count := fiber_size u inj R (show R ⊆ S from sdiff_subset)
  change R.card ≤ 2*(R.image V).card at count
  change (S.image V).card ≤ 9 at small
  have rem : R.card = S.card - E.card := card_sdiff_of_subset (filter_subset _ _)
  have many : 3 ≤ E.card := by omega
  obtain ⟨c,track,bound⟩ := OMA.CircumradiusOverlap.radius_coloring X gp
  let B : Finset ℝ² := {x,y}
  have bx : B ⊆ X := insert_subset (sx hx) (singleton_subset_iff.mpr (sx hy))
  have bc : B.card = 2 := card_pair xy
  have eval (z : ℝ²) (hz : z ∈ E) :
      z ∈ X \ B ∧ 0 ≤ c (insert z B) ∧
      score (u x ^ 2) (u y ^ 2) p = 4*(A*(c (insert z B))^2) := by
    have zs := (mem_filter.mp hz).1
    have vals : V z = p ∨ V z = q := (mem_filter.mp hz).2
    have xz : x ≠ z := by rintro rfl;exact vals.elim xp xq
    have yz : y ≠ z := by rintro rfl;exact vals.elim yp yq
    have zb : z ∉ B := by simp [B,xz.symm,yz.symm]
    have tri : (insert z B).card = 3 := by rw [card_insert_of_notMem zb,bc]
    have circle := (track _ (insert_subset (sx zs) bx) tri _).mp rfl
    have circle' : OnCircleOfRadius {x,y,z} (c (insert z B)) := by
      rw [show ({x,y,z} : Finset ℝ²) = insert z B by unfold B;ext; simp;tauto]
      exact circle
    have h := spec x hx y hy z zs xy xz yz _ circle'
    obtain ⟨o,ho⟩ := circle
    have nonneg : 0 ≤ c (insert z B) := (dist_nonneg (x:=z) (y:=o)).trans_eq (ho z (mem_insert_self ..))
    refine ⟨mem_sdiff.mpr ⟨sx zs,zb⟩,nonneg,?_⟩
    change score (u x ^ 2) (u y ^ 2) (V z) = _ at h
    rcases vals with h'|h'
    · rwa [h'] at h
    · rw [tie,← h'];exact h
  obtain ⟨w,hw⟩ := card_pos.mp (by omega : 0 < E.card)
  have sub : E ⊆ (X \ B).filter (fun z => c (insert z B) = c (insert w B)) := by
    intro z hz
    obtain ⟨h1,h2,h3⟩ := eval z hz
    obtain ⟨-,h4,h5⟩ := eval w hw
    apply mem_filter.mpr
    refine ⟨h1,?_⟩
    have sq : c (insert z B)^2 = c (insert w B)^2 :=
      mul_left_cancel₀ pos.ne' (mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0) (h3.symm.trans h5))
    nlinarith
  have := (card_le_card sub).trans (bound B bx bc (c (insert w B)))
  omega

set_option maxHeartbeats 2600000 in
lemma normalized17 {X S : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (sx : S ⊆ X) (card : 17 ≤ S.card) (u v : ℝ² → ℝ) {A : ℝ} (pos : 0 < A)
    (hyp : ∀ x ∈ S, u x * v x = 1)
    (iso : ∀ x y : ℝ², (u x-u y)^2+(v x-v y)^2 = A*dist x y^2) :
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y := by
  have inv : ∀ x ∈ S, (u x)⁻¹ = v x := fun x hx => inv_eq_of_mul_eq_one_right (hyp x hx)
  have inj : Set.InjOn u (S : Set ℝ²) := by
    intro a ha b hb eq
    have e := iso a b
    rw [← inv a ha,← inv b hb,eq,sub_self,sub_self] at e
    norm_num at e
    exact e.resolve_left pos.ne'

  let V := fun z => u z ^ 2
  by_cases big : 10 ≤ (S.image V).card
  · exact ten_image gp sx u v big pos hyp iso
  have card9 : 9 ≤ (S.image V).card := by
    have h := fiber_size u inj S (Subset.refl _)
    change S.card ≤ 2*(S.image V).card at h
    omega
  obtain ⟨p,ps,lt⟩ := from_image S V card9
  have nz : ∀ x ∈ S, u x ≠ 0 := fun x hx => left_ne_zero_of_mul ((hyp x hx).trans_ne one_ne_zero)
  have spec : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      x ≠ y → x ≠ z → y ≠ z → ∀ r, OnCircleOfRadius {x,y,z} r →
        score (u x ^ 2) (u y ^ 2) (u z ^ 2) = 4*(A*r^2) := by
    intro x hx y hy z hz xy xz yz r circ
    obtain ⟨o,ho⟩ := circ
    have e (w : ℝ²) (hw : w ∈ S) (h : w ∈ ({x,y,z} : Finset ℝ²)) :
        gap (u w) (u o) (v o) = A*r^2 := by
      unfold gap
      rw [inv w hw,iso,ho w h]
    exact (radius (nz _ hx) (nz _ hy) (nz _ hz) (fun h => xy (inj hx hy h))
      (fun h => xz (inj hx hz h)) (fun h => yz (inj hy hz h))
      (e x hx (by simp)) (e y hy (by simp)) (e z hz (by simp))).symm
  let q := fun i => V (p i)
  have neq : ∀ i j, i < 9 → j < 9 → i ≠ j → q i ≠ q j := by
    intro i j h g d
    rcases lt_or_gt_of_ne d with f|f
    · exact (lt i j f g).ne
    · exact (lt j i f h).ne'
  have diff : ∀ i j, i < j → j < 9 → p i ≠ p j :=
    fun i j ij hj h => (lt i j ij hj).ne (congrArg V h)
  have positive : ∀ i < 9, 0 < q i := fun i hi => sq_pos_of_ne_zero (nz _ (ps i hi))
  refine of_nine gp p (fun i h => sx (ps i h)) diff _
    (nine_scores q positive lt ?_) (fun r => 4*(A*r^2)) ?_
  · intro i j k l h
    exact no_tie gp sx card u inj (by change (S.image V).card ≤ 9;omega) A pos spec
      (p i) (p j) (ps _ (by omega)) (ps _ (by omega)) (diff i j (by omega) (by omega))
      (q k) (q l) (mem_image_of_mem V (ps k (by omega))) (mem_image_of_mem V (ps l (by omega)))
      (neq i k (by omega) (by omega) (by omega)) (neq i l (by omega) (by omega) (by omega))
      (neq j k (by omega) (by omega) (by omega)) (neq j l (by omega) (by omega) (by omega))
      (neq k l (by omega) (by omega) (by omega))
  · intro i j k ij jk k9
    exact spec _ (ps i (by omega)) _ (ps j (by omega)) _ (ps k k9)
      (diff i j ij (by omega)) (diff i k (ij.trans jk) k9) (diff j k jk k9)
end HyperbolaEight

theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H2_R1_H4_R1.H1 := by
  intro X S gp sx card u v A pos hyp iso
  exact HyperbolaEight.normalized17 gp sx card u v pos hyp iso
