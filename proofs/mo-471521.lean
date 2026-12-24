import OMAStatements.S_mo_471521
import Mathlib

namespace P471521
open OMA.S_mo_471521

def mulL (N : ℕ) (a b : List ℚ) : List ℚ :=
  (List.range (N + 1)).map (fun n =>
    ((List.range (n + 1)).map (fun i => a.getD i 0 * b.getD (n - i) 0)).sum)

def Rep (N : ℕ) (f : PowerSeries ℚ) (L : List ℚ) : Prop :=
  ∀ n ≤ N, PowerSeries.coeff n f = L.getD n 0

theorem getD_map_range (F : ℕ → ℚ) (N n : ℕ) (h : n ≤ N) :
    ((List.range (N + 1)).map F).getD n 0 = F n := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

theorem sum_range_list (f : ℕ → ℚ) :
    ∀ m, ∑ k ∈ Finset.range m, f k = ((List.range m).map f).sum
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, sum_range_list f m, List.range_succ, List.map_append,
      List.sum_append]
    simp

theorem rep_mul (N : ℕ) (f g : PowerSeries ℚ) (a b : List ℚ) (hf : Rep N f a)
    (hg : Rep N g b) : Rep N (f * g) (mulL N a b) := by
  intro n hn
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g), mulL,
    getD_map_range _ _ _ hn, ← sum_range_list]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' := Finset.mem_range.1 hi
  rw [hf i (by omega), hg (n - i) (by omega)]

def hypL (N : ℕ) (a b : ℚ) : List ℚ := (List.range (N + 1)).map (hypCoeff a b)

theorem rep_F (N : ℕ) (a b : ℚ) : Rep N (F a b) (hypL N a b) := by
  intro n hn
  rw [F, PowerSeries.coeff_mk, hypL, getD_map_range _ _ _ hn]

def L1A : List ℚ := hypL 48 (1 / 12) (5 / 12)
def L2A : List ℚ := mulL 48 L1A L1A
def L3A : List ℚ := mulL 48 L2A L1A
def L6A : List ℚ := mulL 48 L3A L3A
def L12A : List ℚ := mulL 48 L6A L6A
def L24A : List ℚ := mulL 48 L12A L12A
def L1B : List ℚ := hypL 48 (1 / 12) (7 / 12)
def L2B : List ℚ := mulL 48 L1B L1B
def L3B : List ℚ := mulL 48 L2B L1B
def L6B : List ℚ := mulL 48 L3B L3B
def L12B : List ℚ := mulL 48 L6B L6B
def L24B : List ℚ := mulL 48 L12B L12B

theorem rep24 (a b : ℚ) (L1 L2 L3 L6 L12 L24 : List ℚ) (h1 : L1 = hypL 48 a b)
    (h2 : L2 = mulL 48 L1 L1) (h3 : L3 = mulL 48 L2 L1) (h6 : L6 = mulL 48 L3 L3)
    (h12 : L12 = mulL 48 L6 L6) (h24 : L24 = mulL 48 L12 L12) :
    Rep 48 (F a b ^ 24) L24 := by
  subst h24 h12 h6 h3 h2 h1
  have r1 : Rep 48 (F a b) (hypL 48 a b) := rep_F 48 a b
  have r2 := rep_mul 48 _ _ _ _ r1 r1
  have r3 := rep_mul 48 _ _ _ _ r2 r1
  have r6 := rep_mul 48 _ _ _ _ r3 r3
  have r12 := rep_mul 48 _ _ _ _ r6 r6
  have r24 := rep_mul 48 _ _ _ _ r12 r12
  have e : F a b ^ 24 = F a b * F a b * F a b * (F a b * F a b * F a b) *
      (F a b * F a b * F a b * (F a b * F a b * F a b)) *
      (F a b * F a b * F a b * (F a b * F a b * F a b) *
      (F a b * F a b * F a b * (F a b * F a b * F a b))) := by ring
  rw [e]
  exact r24

theorem repA : Rep 48 (F (1 / 12) (5 / 12) ^ 24) L24A :=
  rep24 _ _ L1A L2A L3A L6A L12A L24A rfl rfl rfl rfl rfl rfl
theorem repB : Rep 48 (F (1 / 12) (7 / 12) ^ 24) L24B :=
  rep24 _ _ L1B L2B L3B L6B L12B L24B rfl rfl rfl rfl rfl rfl

theorem check : ∀ p ∈ ([5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ),
    ((p : ℤ) ∣ (L24A.getD (p - 1) 0 - L24B.getD (p - 1) 0).num) := by
  decide +kernel

end P471521

open OMA.S_mo_471521 P471521 in
theorem OMA.solution : type_of% @OMA.S_mo_471521.main := by
  intro p hp h5 h50
  rw [map_sub, repA (p - 1) (by omega), repB (p - 1) (by omega)]
  apply check p
  interval_cases p <;> first | (exfalso; norm_num at hp; done) | simp
