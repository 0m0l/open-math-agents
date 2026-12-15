import OMAStatements.S_oeis_a397153
import Mathlib

-- Tong Niu, arXiv 2611.26640, Theorem 1.
namespace OMA.S_oeis_a397153

def exceptionalValues : List ℕ := [0, 12, 18, 26, 33, 40, 47, 55, 62, 70, 77, 86, 92]

def residueValues : List ℕ := [5, 12, 19, 27, 34, 42]

def prediction (n : ℕ) : ℕ :=
  if n < 13 then exceptionalValues[n]! else 44 * (n / 6) + residueValues[n % 6]!

theorem prediction_zero : prediction 0 = 0 := by decide

theorem prediction_add_six (n : ℕ) (hn : 13 ≤ n) :
    prediction (n + 6) = prediction n + 44 := by
  have hn' : 13 ≤ n + 6 := by omega
  rw [prediction, prediction, if_neg (by omega : ¬n + 6 < 13), if_neg (by omega : ¬n < 13),
    show (n + 6) % 6 = n % 6 by omega,
    show (n + 6) / 6 = n / 6 + 1 by omega]
  omega

theorem snakeList_length_le {n : ℕ} {l : List (Fin 12 × Fin n)} (hl : IsSnake l) :
    l.length ≤ 12 * n := by
  have h := Fintype.card_le_of_injective _ (List.nodup_iff_injective_get.mp hl.1)
  simpa using h

theorem snakeLengths_nonempty (n : ℕ) :
    ({k : ℕ | ∃ l : List (Fin 12 × Fin n), IsSnake l ∧ l.length = k} : Set ℕ).Nonempty := by
  refine ⟨0, [], ⟨List.nodup_nil, ?_⟩, rfl⟩
  simp

theorem snakeLengths_bddAbove (n : ℕ) :
    BddAbove {k : ℕ | ∃ l : List (Fin 12 × Fin n), IsSnake l ∧ l.length = k} := by
  refine ⟨12 * n, ?_⟩
  rintro _ ⟨l, hl, rfl⟩
  exact snakeList_length_le hl

theorem le_a_of_snake {n : ℕ} {l : List (Fin 12 × Fin n)} (hl : IsSnake l) :
    l.length ≤ a n :=
  le_csSup (snakeLengths_bddAbove n) ⟨l, hl, rfl⟩

theorem a_le_of_snakeLengths {n b : ℕ}
    (hb : ∀ l : List (Fin 12 × Fin n), IsSnake l → l.length ≤ b) : a n ≤ b := by
  refine csSup_le (snakeLengths_nonempty n) ?_
  rintro _ ⟨l, hl, rfl⟩
  exact hb l hl

theorem a_zero : a 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply a_le_of_snakeLengths
  intro l hl
  simpa using snakeList_length_le hl

open PowerSeries

theorem prediction_series :
    (PowerSeries.mk fun n => (prediction n : ℤ)) *
        ((1 - X) ^ 2 * (1 + X) * (1 - X + X ^ 2) * (1 + X + X ^ 2)) =
      X * (12 + 6 * X + 8 * X ^ 2 + 7 * X ^ 3 + 7 * X ^ 4 + 7 * X ^ 5 - 4 * X ^ 6 + X ^ 7 +
        2 * X ^ 10 - X ^ 11 - X ^ 16 + X ^ 17 - X ^ 18) := by
  let p : PowerSeries ℤ := PowerSeries.mk fun n => (prediction n : ℤ)
  change p * _ = _
  rw [show ((1 - X) ^ 2 * (1 + X) * (1 - X + X ^ 2) * (1 + X + X ^ 2) : PowerSeries ℤ) =
    1 - X ^ 1 - X ^ 6 + X ^ 7 by ring]
  rw [show (X * (12 + 6 * X + 8 * X ^ 2 + 7 * X ^ 3 + 7 * X ^ 4 + 7 * X ^ 5 -
      4 * X ^ 6 + X ^ 7 + 2 * X ^ 10 - X ^ 11 - X ^ 16 + X ^ 17 - X ^ 18) : PowerSeries ℤ) =
      C 12 * X ^ 1 + C 6 * X ^ 2 + C 8 * X ^ 3 + C 7 * X ^ 4 + C 7 * X ^ 5 +
      C 7 * X ^ 6 - C 4 * X ^ 7 + X ^ 8 + C 2 * X ^ 11 - X ^ 12 - X ^ 17 + X ^ 18 -
      X ^ 19 by
        norm_num [map_ofNat]
        ring]
  rw [mul_add, mul_sub, mul_sub, mul_one]
  ext n
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_C, coeff_X_pow, p, coeff_mk]
  by_cases hn : 20 ≤ n
  · have hn₁ : 13 ≤ n - 7 := by omega
    have hn₂ : 13 ≤ n - 6 := by omega
    have h₁ := congrArg (fun m : ℕ => (m : ℤ)) (prediction_add_six (n - 7) hn₁)
    have h₂ := congrArg (fun m : ℕ => (m : ℤ)) (prediction_add_six (n - 6) hn₂)
    rw [show n - 7 + 6 = n - 1 by omega] at h₁
    rw [show n - 6 + 6 = n by omega] at h₂
    simp only [Nat.cast_add, Nat.cast_ofNat] at h₁ h₂
    simp [show 1 ≤ n by omega, show 6 ≤ n by omega, show 7 ≤ n by omega,
      show n ≠ 8 by omega, show n ≠ 12 by omega, show n ≠ 17 by omega,
      show n ≠ 18 by omega, show n ≠ 19 by omega]
    omega
  · interval_cases n <;> norm_num [prediction, exceptionalValues, residueValues]

theorem generating_function_of_prediction (ha : ∀ n, a n = prediction n) :
    (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) *
        ((1 - X) ^ 2 * (1 + X) * (1 - X + X ^ 2) * (1 + X + X ^ 2)) =
      X * (12 + 6 * X + 8 * X ^ 2 + 7 * X ^ 3 + 7 * X ^ 4 + 7 * X ^ 5 - 4 * X ^ 6 + X ^ 7 +
        2 * X ^ 10 - X ^ 11 - X ^ 16 + X ^ 17 - X ^ 18) := by
  convert prediction_series using 2
  ext n
  simp only [coeff_mk, ha]
  split
  · next hn => subst n; simp [prediction_zero]
  · rfl


/-- A walk records the number of column boundaries crossed and the reduced cost. -/
inductive WeightedWalk {State : Type} (step : State → State → ℕ → ℤ → Prop) :
    State → State → ℕ → ℤ → Prop
  | nil (s : State) : WeightedWalk step s s 0 0
  | cons {s t u : State} {d n : ℕ} {v w : ℤ}
      (h : step s t d v) (tail : WeightedWalk step t u n w) :
      WeightedWalk step s u (d + n) (v + w)

/-- A finite suffix bound is inherited by every predecessor, with its edge cost added. -/
theorem adj_symm {n : ℕ} {p q : Fin 12 × Fin n} (h : Adj p q) : Adj q p := by
  unfold Adj at *
  tauto

instance adjDecidable {n : ℕ} (p q : Fin 12 × Fin n) : Decidable (Adj p q) := by
  unfold Adj
  infer_instance

def rankAt {n : ℕ} (packed : ℕ) (p : Fin 12 × Fin n) : ℕ :=
  packed / 2 ^ (9 * (p.2.val * 12 + p.1.val)) % 512

def rankStep (u v : ℕ) : Prop :=
  u = 0 ∨ v = 0 ∨ u + 1 = v ∨ v + 1 = u

instance (u v : ℕ) : Decidable (rankStep u v) := by
  unfold rankStep
  infer_instance

def rankGridSafe {n : ℕ} (rank : Fin 12 × Fin n → ℕ) : Prop :=
  ∀ (r : Fin 12) (c : Fin n),
    (if hr : r.val + 1 < 12 then rankStep (rank (r, c)) (rank (⟨r.val + 1, hr⟩, c))
      else True) ∧
    (if hc : c.val + 1 < n then rankStep (rank (r, c)) (rank (r, ⟨c.val + 1, hc⟩))
      else True)

instance {n : ℕ} (rank : Fin 12 × Fin n → ℕ) : Decidable (rankGridSafe rank) := by
  unfold rankGridSafe
  infer_instance

theorem rankStep_symm {u v : ℕ} (h : rankStep u v) : rankStep v u := by
  unfold rankStep at *
  tauto

theorem rankGridSafe_of_adj {n : ℕ} {rank : Fin 12 × Fin n → ℕ}
    (hs : rankGridSafe rank) {p q : Fin 12 × Fin n} (ha : Adj p q) :
    rankStep (rank p) (rank q) := by
  obtain ⟨r, c⟩ := p
  obtain ⟨r', c'⟩ := q
  rcases ha with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
  · have eqr : r = r' := Fin.ext hr
    subst r'
    have h := (hs r c).2
    have he : c.val + 1 < n := hc.symm ▸ c'.isLt
    rw [dif_pos he] at h
    simpa [show (⟨c.val + 1, he⟩ : Fin n) = c' from Fin.ext hc] using h
  · have eqr : r = r' := Fin.ext hr
    subst r'
    apply rankStep_symm
    have h := (hs r c').2
    have he : c'.val + 1 < n := hc.symm ▸ c.isLt
    rw [dif_pos he] at h
    simpa [show (⟨c'.val + 1, he⟩ : Fin n) = c from Fin.ext hc] using h
  · have eqc : c = c' := Fin.ext hc
    subst c'
    have h := (hs r c).1
    have he : r.val + 1 < 12 := hr.symm ▸ r'.isLt
    rw [dif_pos he] at h
    simpa [show (⟨r.val + 1, he⟩ : Fin 12) = r' from Fin.ext hr] using h
  · have eqc : c = c' := Fin.ext hc
    subst c'
    apply rankStep_symm
    have h := (hs r' c).1
    have he : r'.val + 1 < 12 := hr.symm ▸ r.isLt
    rw [dif_pos he] at h
    simpa [show (⟨r'.val + 1, he⟩ : Fin 12) = r from Fin.ext hr] using h

theorem isSnake_of_rank {n : ℕ} {l : List (Fin 12 × Fin n)}
    {rank : Fin 12 × Fin n → ℕ}
    (hidx : ∀ i : Fin l.length, rank (l.get i) = i.val + 1)
    (hseq : l.IsChain Adj) (hgrid : rankGridSafe rank) : IsSnake l := by
  constructor
  · rw [List.nodup_iff_injective_get]
    intro i j h
    apply Fin.ext
    have he := congrArg rank h
    change rank (l.get i) = rank (l.get j) at he
    rw [hidx i, hidx j] at he
    omega
  · intro i j hi hj
    constructor
    · intro ha
      have he := rankGridSafe_of_adj hgrid ha
      change rankStep (rank (l.get ⟨i, hi⟩)) (rank (l.get ⟨j, hj⟩)) at he
      rw [hidx, hidx] at he
      unfold rankStep at he
      simp only [Fin.val_mk] at he
      omega
    · rintro (h | h)
      · subst j
        exact List.isChain_iff_getElem.mp hseq i hj
      · subst i
        exact adj_symm (List.isChain_iff_getElem.mp hseq j hi)


-- Explicit witnesses from Tong Niu, arXiv 2611.26640, Appendix A.

def witness_1 : List (Fin 12 × Fin 1) :=
  [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0),
  (8, 0), (9, 0), (10, 0), (11, 0)]

def rank_1 : Fin 12 × Fin 1 → ℕ :=
  rankAt 7619545162893119518949182800897

structure Verify_1 where
  indexed : ∀ i : Fin witness_1.length, rank_1 (witness_1.get i) = i.val + 1
  chain : witness_1.IsChain Adj
  localGrid : rankGridSafe rank_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def verified_1 : Verify_1 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem lower_1 : 12 ≤ a 1 := by
  have hs : IsSnake witness_1 :=
    isSnake_of_rank verified_1.indexed verified_1.chain verified_1.localGrid
  exact le_csSup
    ⟨12, by
      rintro _ ⟨l, hl, rfl⟩
      have hc := Fintype.card_le_of_injective _ (List.nodup_iff_injective_get.mp hl.1)
      simpa using hc⟩
    ⟨witness_1, hs, rfl⟩

def witness_2 : List (Fin 12 × Fin 2) :=
  [(0, 1), (0, 0), (1, 0), (2, 0), (2, 1), (3, 1), (4, 1), (4, 0),
  (5, 0), (6, 0), (6, 1), (7, 1), (8, 1), (8, 0), (9, 0), (10, 0),
  (10, 1), (11, 1)]

def rank_2 : Fin 12 × Fin 2 → ℕ :=
  rankAt 3709214760619238505243742966751967483108171507404502426799048194

structure Verify_2 where
  indexed : ∀ i : Fin witness_2.length, rank_2 (witness_2.get i) = i.val + 1
  chain : witness_2.IsChain Adj
  localGrid : rankGridSafe rank_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def verified_2 : Verify_2 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem lower_2 : 18 ≤ a 2 := by
  have hs : IsSnake witness_2 :=
    isSnake_of_rank verified_2.indexed verified_2.chain verified_2.localGrid
  exact le_csSup
    ⟨24, by
      rintro _ ⟨l, hl, rfl⟩
      have hc := Fintype.card_le_of_injective _ (List.nodup_iff_injective_get.mp hl.1)
      simpa using hc⟩
    ⟨witness_2, hs, rfl⟩

def witness_3 : List (Fin 12 × Fin 3) :=
  [(1, 2), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (2, 1), (3, 1),
  (3, 2), (4, 2), (5, 2), (6, 2), (7, 2), (8, 2), (9, 2), (10, 2),
  (11, 2), (11, 1), (11, 0), (10, 0), (9, 0), (8, 0), (7, 0), (6, 0),
  (5, 0), (4, 0)]

def rank_3 : Fin 12 × Fin 3 → ℕ :=
  rankAt 1136832864090381086204979602873471020809061627837024509858919214721085791506147332297003044964868

structure Verify_3 where
  indexed : ∀ i : Fin witness_3.length, rank_3 (witness_3.get i) = i.val + 1
  chain : witness_3.IsChain Adj
  localGrid : rankGridSafe rank_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def verified_3 : Verify_3 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem lower_3 : 26 ≤ a 3 := by
  have hs : IsSnake witness_3 :=
    isSnake_of_rank verified_3.indexed verified_3.chain verified_3.localGrid
  exact le_csSup
    ⟨36, by
      rintro _ ⟨l, hl, rfl⟩
      have hc := Fintype.card_le_of_injective _ (List.nodup_iff_injective_get.mp hl.1)
      simpa using hc⟩
    ⟨witness_3, hs, rfl⟩

def witness_4 : List (Fin 12 × Fin 4) :=
  [(11, 1), (11, 0), (10, 0), (9, 0), (8, 0), (7, 0), (7, 1), (6, 1),
  (5, 1), (5, 0), (4, 0), (3, 0), (2, 0), (1, 0), (1, 1), (0, 1),
  (0, 2), (0, 3), (1, 3), (2, 3), (2, 2), (3, 2), (4, 2), (4, 3),
  (5, 3), (6, 3), (7, 3), (8, 3), (8, 2), (9, 2), (10, 2), (10, 3),
  (11, 3)]

def rank_4 : Fin 12 × Fin 4 → ℕ :=
  rankAt 716182752667069167288952215069424661570249227050950591370823607353799046032878294023520262588626131025370757438058930235105352704

structure Verify_4 where
  indexed : ∀ i : Fin witness_4.length, rank_4 (witness_4.get i) = i.val + 1
  chain : witness_4.IsChain Adj
  localGrid : rankGridSafe rank_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def verified_4 : Verify_4 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem lower_4 : 33 ≤ a 4 := by
  have hs : IsSnake witness_4 :=
    isSnake_of_rank verified_4.indexed verified_4.chain verified_4.localGrid
  exact le_csSup
    ⟨48, by
      rintro _ ⟨l, hl, rfl⟩
      have hc := Fintype.card_le_of_injective _ (List.nodup_iff_injective_get.mp hl.1)
      simpa using hc⟩
    ⟨witness_4, hs, rfl⟩

def witness_5 : List (Fin 12 × Fin 5) :=
  [(1, 4), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0),
  (2, 1), (2, 2), (2, 3), (3, 3), (3, 4), (4, 4), (5, 4), (6, 4),
  (7, 4), (7, 3), (8, 3), (9, 3), (9, 4), (10, 4), (11, 4), (11, 3),
  (11, 2), (11, 1), (11, 0), (10, 0), (9, 0), (9, 1), (8, 1), (7, 1),
  (7, 0), (6, 0), (5, 0), (4, 0), (4, 1), (4, 2), (5, 2), (6, 2)]

def rank_5 : Fin 12 × Fin 5 → ℕ :=
  rankAt 161982328718117115718719384501383993701019534464899854432533127746092773531530128530231886030913517299346995102884347487018923357739987790120647070207637964459526

structure Verify_5 where
  indexed : ∀ i : Fin witness_5.length, rank_5 (witness_5.get i) = i.val + 1
  chain : witness_5.IsChain Adj
  localGrid : rankGridSafe rank_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def verified_5 : Verify_5 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem lower_5 : 40 ≤ a 5 := by
  have hs : IsSnake witness_5 :=
    isSnake_of_rank verified_5.indexed verified_5.chain verified_5.localGrid
  exact le_csSup
    ⟨60, by
      rintro _ ⟨l, hl, rfl⟩
      have hc := Fintype.card_le_of_injective _ (List.nodup_iff_injective_get.mp hl.1)
      simpa using hc⟩
    ⟨witness_5, hs, rfl⟩

def witness_6 : List (Fin 12 × Fin 6) :=
  [(0, 4), (0, 5), (1, 5), (2, 5), (2, 4), (2, 3), (1, 3), (1, 2),
  (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (2, 1), (3, 1), (4, 1),
  (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (10, 1),
  (11, 1), (11, 2), (11, 3), (10, 3), (9, 3), (9, 2), (8, 2), (7, 2),
  (6, 2), (5, 2), (5, 3), (4, 3), (4, 4), (4, 5), (5, 5), (6, 5),
  (6, 4), (7, 4), (8, 4), (8, 5), (9, 5), (10, 5), (11, 5)]

def rank_6 : Fin 12 × Fin 6 → ℕ :=
  rankAt 107422700246505570916282092200241052762974492725171798312083674370267199802043219545217192917241578937536780913299617079147937449948517293959880841540470915904625352348589653968681166133880166411

structure Verify_6 where
  indexed : ∀ i : Fin witness_6.length, rank_6 (witness_6.get i) = i.val + 1
  chain : witness_6.IsChain Adj
  localGrid : rankGridSafe rank_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def verified_6 : Verify_6 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem lower_6 : 47 ≤ a 6 := by
  have hs : IsSnake witness_6 :=
    isSnake_of_rank verified_6.indexed verified_6.chain verified_6.localGrid
  exact le_csSup
    ⟨72, by
      rintro _ ⟨l, hl, rfl⟩
      have hc := Fintype.card_le_of_injective _ (List.nodup_iff_injective_get.mp hl.1)
      simpa using hc⟩
    ⟨witness_6, hs, rfl⟩

def witness_7 : List (Fin 12 × Fin 7) :=
  [(1, 6), (0, 6), (0, 5), (0, 4), (1, 4), (2, 4), (2, 5), (3, 5),
  (3, 6), (4, 6), (5, 6), (6, 6), (7, 6), (7, 5), (8, 5), (9, 5),
  (9, 6), (10, 6), (11, 6), (11, 5), (11, 4), (10, 4), (10, 3), (9, 3),
  (9, 2), (8, 2), (7, 2), (7, 3), (6, 3), (6, 4), (5, 4), (4, 4),
  (4, 3), (3, 3), (3, 2), (2, 2), (1, 2), (0, 2), (0, 1), (0, 0),
  (1, 0), (2, 0), (3, 0), (4, 0), (4, 1), (5, 1), (6, 1), (6, 0),
  (7, 0), (8, 0), (9, 0), (10, 0), (10, 1), (11, 1), (11, 2)]

def rank_7 : Fin 12 × Fin 7 → ℕ :=
  rankAt 14091742109661584152646718878337422765604480977201089310580293677221516360681790962416330914426407276139636489800739809706467527521021908654132319624172822041656607424831123831932565385022555611437573265646826788168466136846888

structure Verify_7 where
  indexed : ∀ i : Fin witness_7.length, rank_7 (witness_7.get i) = i.val + 1
  chain : witness_7.IsChain Adj
  localGrid : rankGridSafe rank_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def verified_7 : Verify_7 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem lower_7 : 55 ≤ a 7 := by
  have hs : IsSnake witness_7 :=
    isSnake_of_rank verified_7.indexed verified_7.chain verified_7.localGrid
  exact le_csSup
    ⟨84, by
      rintro _ ⟨l, hl, rfl⟩
      have hc := Fintype.card_le_of_injective _ (List.nodup_iff_injective_get.mp hl.1)
      simpa using hc⟩
    ⟨witness_7, hs, rfl⟩

def witness_8 : List (Fin 12 × Fin 8) :=
  [(2, 7), (1, 7), (1, 6), (0, 6), (0, 5), (0, 4), (1, 4), (2, 4),
  (2, 5), (3, 5), (3, 6), (4, 6), (4, 7), (5, 7), (6, 7), (7, 7),
  (8, 7), (9, 7), (10, 7), (11, 7), (11, 6), (11, 5), (10, 5), (9, 5),
  (8, 5), (7, 5), (6, 5), (5, 5), (5, 4), (4, 4), (4, 3), (3, 3),
  (3, 2), (2, 2), (1, 2), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0),
  (3, 0), (4, 0), (4, 1), (5, 1), (5, 2), (6, 2), (6, 3), (7, 3),
  (8, 3), (9, 3), (10, 3), (11, 3), (11, 2), (11, 1), (11, 0), (10, 0),
  (9, 0), (9, 1), (8, 1), (7, 1), (7, 0), (6, 0)]

def rank_8 : Fin 12 × Fin 8 → ℕ :=
  rankAt 4813742473162744150622406471272778414569420274960621595894605537653896308329916220241852583423112103188010633956560456703944383272687512795534379773835422450460305345153168894689342460342158866617463811223565225043768215518622710861228199560513421893324262950

structure Verify_8 where
  indexed : ∀ i : Fin witness_8.length, rank_8 (witness_8.get i) = i.val + 1
  chain : witness_8.IsChain Adj
  localGrid : rankGridSafe rank_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def verified_8 : Verify_8 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem lower_8 : 62 ≤ a 8 := by
  have hs : IsSnake witness_8 :=
    isSnake_of_rank verified_8.indexed verified_8.chain verified_8.localGrid
  exact le_csSup
    ⟨96, by
      rintro _ ⟨l, hl, rfl⟩
      have hc := Fintype.card_le_of_injective _ (List.nodup_iff_injective_get.mp hl.1)
      simpa using hc⟩
    ⟨witness_8, hs, rfl⟩

def witness_9 : List (Fin 12 × Fin 9) :=
  [(3, 8), (2, 8), (2, 7), (1, 7), (1, 6), (0, 6), (0, 5), (0, 4),
  (1, 4), (2, 4), (2, 5), (3, 5), (3, 6), (4, 6), (4, 7), (5, 7),
  (5, 8), (6, 8), (7, 8), (7, 7), (7, 6), (6, 6), (6, 5), (5, 5),
  (5, 4), (4, 4), (4, 3), (3, 3), (3, 2), (2, 2), (1, 2), (0, 2),
  (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (4, 1), (5, 1),
  (5, 2), (6, 2), (6, 3), (7, 3), (7, 4), (8, 4), (8, 5), (9, 5),
  (9, 6), (9, 7), (9, 8), (10, 8), (11, 8), (11, 7), (11, 6), (11, 5),
  (11, 4), (10, 4), (10, 3), (10, 2), (11, 2), (11, 1), (11, 0), (10, 0),
  (9, 0), (9, 1), (8, 1), (7, 1), (7, 0), (6, 0)]

def rank_9 : Fin 12 × Fin 9 → ℕ :=
  rankAt 4139946376061924114655751813409049045890915079788368171712102019777544567452946304182156047806425575469264926412506135267470847000606257534411045043935464821501704489897942298863676928482120779741014513867007237054783491543263665657236249493057086597353819588768101689038007630117034362160674

structure Verify_9 where
  indexed : ∀ i : Fin witness_9.length, rank_9 (witness_9.get i) = i.val + 1
  chain : witness_9.IsChain Adj
  localGrid : rankGridSafe rank_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def verified_9 : Verify_9 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem lower_9 : 70 ≤ a 9 := by
  have hs : IsSnake witness_9 :=
    isSnake_of_rank verified_9.indexed verified_9.chain verified_9.localGrid
  exact le_csSup
    ⟨108, by
      rintro _ ⟨l, hl, rfl⟩
      have hc := Fintype.card_le_of_injective _ (List.nodup_iff_injective_get.mp hl.1)
      simpa using hc⟩
    ⟨witness_9, hs, rfl⟩

def witness_10 : List (Fin 12 × Fin 10) :=
  [(5, 9), (4, 9), (4, 8), (3, 8), (2, 8), (2, 9), (1, 9), (0, 9),
  (0, 8), (0, 7), (1, 7), (1, 6), (1, 5), (1, 4), (0, 4), (0, 3),
  (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3),
  (3, 3), (3, 4), (3, 5), (3, 6), (4, 6), (5, 6), (5, 7), (6, 7),
  (6, 8), (7, 8), (7, 9), (8, 9), (9, 9), (10, 9), (11, 9), (11, 8),
  (11, 7), (10, 7), (9, 7), (8, 7), (8, 6), (7, 6), (7, 5), (6, 5),
  (6, 4), (5, 4), (5, 3), (5, 2), (4, 2), (4, 1), (4, 0), (5, 0),
  (6, 0), (6, 1), (7, 1), (7, 2), (7, 3), (8, 3), (8, 4), (9, 4),
  (9, 5), (10, 5), (11, 5), (11, 4), (11, 3), (10, 3), (10, 2), (9, 2),
  (9, 1), (9, 0), (10, 0), (11, 0), (11, 1)]

def rank_10 : Fin 12 × Fin 10 → ℕ :=
  rankAt 988592317929661376737501471775301752646045293938839957708846916777993514716626237559677950873043080575069009404687231849525187589753945865272936007958600105729816283750434695888852842886311982470362028441236828983480376777817915303666663140057549118327427025893329827403747838513394081908544475175555193095837750502242920467

structure Verify_10 where
  indexed : ∀ i : Fin witness_10.length, rank_10 (witness_10.get i) = i.val + 1
  chain : witness_10.IsChain Adj
  localGrid : rankGridSafe rank_10

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def verified_10 : Verify_10 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem lower_10 : 77 ≤ a 10 := by
  have hs : IsSnake witness_10 :=
    isSnake_of_rank verified_10.indexed verified_10.chain verified_10.localGrid
  exact le_csSup
    ⟨120, by
      rintro _ ⟨l, hl, rfl⟩
      have hc := Fintype.card_le_of_injective _ (List.nodup_iff_injective_get.mp hl.1)
      simpa using hc⟩
    ⟨witness_10, hs, rfl⟩

def witness_11 : List (Fin 12 × Fin 11) :=
  [(5, 10), (4, 10), (4, 9), (3, 9), (2, 9), (2, 10), (1, 10), (0, 10),
  (0, 9), (0, 8), (1, 8), (1, 7), (1, 6), (0, 6), (0, 5), (0, 4),
  (1, 4), (2, 4), (2, 5), (3, 5), (3, 6), (3, 7), (4, 7), (5, 7),
  (5, 8), (6, 8), (6, 9), (7, 9), (7, 10), (8, 10), (9, 10), (10, 10),
  (11, 10), (11, 9), (11, 8), (10, 8), (9, 8), (8, 8), (8, 7), (7, 7),
  (7, 6), (6, 6), (6, 5), (5, 5), (5, 4), (4, 4), (4, 3), (3, 3),
  (3, 2), (2, 2), (1, 2), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0),
  (3, 0), (4, 0), (4, 1), (5, 1), (5, 2), (6, 2), (6, 3), (7, 3),
  (7, 4), (8, 4), (8, 5), (9, 5), (9, 6), (10, 6), (11, 6), (11, 5),
  (11, 4), (10, 4), (10, 3), (10, 2), (11, 2), (11, 1), (11, 0), (10, 0),
  (9, 0), (9, 1), (8, 1), (7, 1), (7, 0), (6, 0)]

def rank_11 : Fin 12 × Fin 11 → ℕ :=
  rankAt 271457680256143454671111122877509680274017705006857384713597022245160835440728872473409651270722698808185756431618726602947788240307834340296511786608552309696745366234141246333424096403627276579808439474011206998333369704248410691368669469561568756238739077167059629189160857234947115553814575686393876398473321965966131282738999331767263118854792331423286

structure Verify_11 where
  indexed : ∀ i : Fin witness_11.length, rank_11 (witness_11.get i) = i.val + 1
  chain : witness_11.IsChain Adj
  localGrid : rankGridSafe rank_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def verified_11 : Verify_11 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem lower_11 : 86 ≤ a 11 := by
  have hs : IsSnake witness_11 :=
    isSnake_of_rank verified_11.indexed verified_11.chain verified_11.localGrid
  exact le_csSup
    ⟨132, by
      rintro _ ⟨l, hl, rfl⟩
      have hc := Fintype.card_le_of_injective _ (List.nodup_iff_injective_get.mp hl.1)
      simpa using hc⟩
    ⟨witness_11, hs, rfl⟩

def witness_12 : List (Fin 12 × Fin 12) :=
  [(5, 0), (6, 0), (6, 1), (7, 1), (8, 1), (8, 0), (9, 0), (10, 0),
  (11, 0), (11, 1), (11, 2), (10, 2), (9, 2), (9, 3), (9, 4), (10, 4),
  (11, 4), (11, 5), (11, 6), (11, 7), (10, 7), (9, 7), (9, 6), (8, 6),
  (8, 5), (7, 5), (7, 4), (6, 4), (6, 3), (5, 3), (5, 2), (4, 2),
  (4, 1), (3, 1), (3, 0), (2, 0), (1, 0), (0, 0), (0, 1), (0, 2),
  (1, 2), (2, 2), (2, 3), (3, 3), (3, 4), (4, 4), (4, 5), (5, 5),
  (5, 6), (6, 6), (6, 7), (7, 7), (7, 8), (8, 8), (8, 9), (9, 9),
  (10, 9), (11, 9), (11, 10), (11, 11), (10, 11), (9, 11), (8, 11), (7, 11),
  (7, 10), (6, 10), (6, 9), (5, 9), (5, 8), (4, 8), (3, 8), (3, 7),
  (3, 6), (2, 6), (2, 5), (1, 5), (0, 5), (0, 6), (0, 7), (1, 7),
  (1, 8), (1, 9), (0, 9), (0, 10), (0, 11), (1, 11), (2, 11), (2, 10),
  (3, 10), (4, 10), (4, 11), (5, 11)]

def rank_12 : Fin 12 × Fin 12 → ℕ :=
  rankAt 160183911862881471169845891676594249303504151991737987206658430100908954735027673268812168581794625994470631438697624933587504599697976214359802348182823721288913064174494594699251110453424274282441948436207340608947773008648031565302343374728143166828884149368059291307762754563024984458855468423540286870622167778704738992884100168684635292536868226203289751883229328163954266447929166374

structure Verify_12 where
  indexed : ∀ i : Fin witness_12.length, rank_12 (witness_12.get i) = i.val + 1
  chain : witness_12.IsChain Adj
  localGrid : rankGridSafe rank_12

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def verified_12 : Verify_12 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem lower_12 : 92 ≤ a 12 := by
  have hs : IsSnake witness_12 :=
    isSnake_of_rank verified_12.indexed verified_12.chain verified_12.localGrid
  exact le_csSup
    ⟨144, by
      rintro _ ⟨l, hl, rfl⟩
      have hc := Fintype.card_le_of_injective _ (List.nodup_iff_injective_get.mp hl.1)
      simpa using hc⟩
    ⟨witness_12, hs, rfl⟩

def witness_13 : List (Fin 12 × Fin 13) :=
  [(0, 6), (0, 5), (1, 5), (1, 4), (1, 3), (0, 3), (0, 2), (0, 1),
  (0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (3, 2), (4, 2), (4, 1),
  (5, 1), (5, 0), (6, 0), (7, 0), (7, 1), (7, 2), (6, 2), (6, 3),
  (5, 3), (5, 4), (4, 4), (3, 4), (3, 5), (3, 6), (2, 6), (2, 7),
  (1, 7), (1, 8), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (1, 12),
  (2, 12), (2, 11), (2, 10), (2, 9), (3, 9), (3, 8), (4, 8), (4, 7),
  (5, 7), (5, 6), (6, 6), (6, 5), (7, 5), (7, 4), (8, 4), (8, 3),
  (9, 3), (9, 2), (9, 1), (9, 0), (10, 0), (11, 0), (11, 1), (11, 2),
  (11, 3), (11, 4), (10, 4), (10, 5), (9, 5), (9, 6), (8, 6), (8, 7),
  (7, 7), (7, 8), (6, 8), (6, 9), (5, 9), (5, 10), (4, 10), (4, 11),
  (4, 12), (5, 12), (6, 12), (6, 11), (7, 11), (8, 11), (8, 12), (9, 12),
  (10, 12), (11, 12), (11, 11), (11, 10), (10, 10), (9, 10), (9, 9), (9, 8),
  (10, 8), (11, 8), (11, 7), (11, 6)]

def rank_13 : Fin 12 × Fin 13 → ℕ :=
  rankAt 77969738595209585798499250069337638068831060207697610710331631340478241550616805996911708114924114172978657951473659433953123333891748861764947084194723255043095999631392899119937021470255064601488707739223982611160788175916267583385066594948880980768467623535366539817805417120891341188443580751931759177192978143552676845698637737991375340608064755901212834312014794771001905231692661250324542325464786202596660942214153

structure Verify_13 where
  indexed : ∀ i : Fin witness_13.length, rank_13 (witness_13.get i) = i.val + 1
  chain : witness_13.IsChain Adj
  localGrid : rankGridSafe rank_13

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def verified_13 : Verify_13 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem lower_13 : 100 ≤ a 13 := by
  have hs : IsSnake witness_13 :=
    isSnake_of_rank verified_13.indexed verified_13.chain verified_13.localGrid
  exact le_csSup
    ⟨156, by
      rintro _ ⟨l, hl, rfl⟩
      have hc := Fintype.card_le_of_injective _ (List.nodup_iff_injective_get.mp hl.1)
      simpa using hc⟩
    ⟨witness_13, hs, rfl⟩

def witness_14 : List (Fin 12 × Fin 14) :=
  [(5, 13), (4, 13), (4, 12), (3, 12), (2, 12), (2, 13), (1, 13), (0, 13),
  (0, 12), (0, 11), (1, 11), (1, 10), (1, 9), (0, 9), (0, 8), (0, 7),
  (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (3, 10), (4, 10), (5, 10),
  (5, 11), (6, 11), (6, 12), (7, 12), (7, 13), (8, 13), (9, 13), (10, 13),
  (11, 13), (11, 12), (11, 11), (10, 11), (9, 11), (8, 11), (8, 10), (7, 10),
  (7, 9), (6, 9), (6, 8), (5, 8), (5, 7), (4, 7), (4, 6), (3, 6),
  (3, 5), (2, 5), (2, 4), (1, 4), (1, 3), (1, 2), (0, 2), (0, 1),
  (0, 0), (1, 0), (2, 0), (2, 1), (3, 1), (3, 2), (3, 3), (4, 3),
  (4, 4), (5, 4), (5, 5), (6, 5), (6, 6), (7, 6), (7, 7), (8, 7),
  (8, 8), (9, 8), (9, 9), (10, 9), (11, 9), (11, 8), (11, 7), (10, 7),
  (10, 6), (9, 6), (9, 5), (8, 5), (8, 4), (8, 3), (7, 3), (6, 3),
  (6, 2), (5, 2), (5, 1), (5, 0), (6, 0), (7, 0), (7, 1), (8, 1),
  (9, 1), (9, 0), (10, 0), (11, 0), (11, 1), (11, 2), (10, 2), (10, 3),
  (10, 4), (11, 4), (11, 5)]

def rank_14 : Fin 12 × Fin 14 → ℕ :=
  rankAt 9277281373252576207504801173811189208160424340676237881175238879344484708222724735989600631097470081599425683289021542695183213014326016833516871460147875373908476538661475373049524146994779233661926503420506725422627917592482201819544104181762763018761049849229756658156346331109149580576631169797473836966766050887721611871099456173051031053728489930211744641078736835136796276667371002490212256516535821182142300956245612495084054161929785748780512313

structure Verify_14 where
  indexed : ∀ i : Fin witness_14.length, rank_14 (witness_14.get i) = i.val + 1
  chain : witness_14.IsChain Adj
  localGrid : rankGridSafe rank_14

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def verified_14 : Verify_14 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem lower_14 : 107 ≤ a 14 := by
  have hs : IsSnake witness_14 :=
    isSnake_of_rank verified_14.indexed verified_14.chain verified_14.localGrid
  exact le_csSup
    ⟨168, by
      rintro _ ⟨l, hl, rfl⟩
      have hc := Fintype.card_le_of_injective _ (List.nodup_iff_injective_get.mp hl.1)
      simpa using hc⟩
    ⟨witness_14, hs, rfl⟩

def witness_15 : List (Fin 12 × Fin 15) :=
  [(5, 14), (4, 14), (4, 13), (3, 13), (2, 13), (2, 14), (1, 14), (0, 14),
  (0, 13), (0, 12), (1, 12), (1, 11), (1, 10), (0, 10), (0, 9), (0, 8),
  (1, 8), (2, 8), (2, 9), (3, 9), (3, 10), (3, 11), (4, 11), (5, 11),
  (5, 12), (6, 12), (6, 13), (7, 13), (7, 14), (8, 14), (9, 14), (10, 14),
  (11, 14), (11, 13), (11, 12), (10, 12), (9, 12), (8, 12), (8, 11), (7, 11),
  (7, 10), (6, 10), (6, 9), (5, 9), (5, 8), (4, 8), (4, 7), (3, 7),
  (3, 6), (2, 6), (2, 5), (1, 5), (1, 4), (0, 4), (0, 3), (0, 2),
  (0, 1), (0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3), (3, 3),
  (3, 4), (4, 4), (4, 5), (5, 5), (5, 6), (6, 6), (6, 7), (7, 7),
  (7, 8), (8, 8), (8, 9), (9, 9), (9, 10), (10, 10), (11, 10), (11, 9),
  (11, 8), (10, 8), (10, 7), (9, 7), (9, 6), (8, 6), (8, 5), (8, 4),
  (7, 4), (6, 4), (6, 3), (5, 3), (5, 2), (4, 2), (4, 1), (4, 0),
  (5, 0), (6, 0), (6, 1), (7, 1), (7, 2), (8, 2), (9, 2), (9, 1),
  (9, 0), (10, 0), (11, 0), (11, 1), (11, 2), (11, 3), (10, 3), (10, 4),
  (10, 5), (11, 5), (11, 6)]

def rank_15 : Fin 12 × Fin 15 → ℕ :=
  rankAt 3010649933130188942418722302893502575636085724603018317030548491146423390092923065384011455266590664237239418184658450397757114210144266745250787432426597535342242630288891632873535458260059017202908139662818426284601586044200717479240642603998670213016619659578326752708485295855093831347478136261304578706760893001532723250362246428425595083088145737277517266487941950744853973204074532264699673574656980414207668320092474747357338246317418425261047351046565522238557342965112981452346

structure Verify_15 where
  indexed : ∀ i : Fin witness_15.length, rank_15 (witness_15.get i) = i.val + 1
  chain : witness_15.IsChain Adj
  localGrid : rankGridSafe rank_15

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def verified_15 : Verify_15 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem lower_15 : 115 ≤ a 15 := by
  have hs : IsSnake witness_15 :=
    isSnake_of_rank verified_15.indexed verified_15.chain verified_15.localGrid
  exact le_csSup
    ⟨180, by
      rintro _ ⟨l, hl, rfl⟩
      have hc := Fintype.card_le_of_injective _ (List.nodup_iff_injective_get.mp hl.1)
      simpa using hc⟩
    ⟨witness_15, hs, rfl⟩

def witness_16 : List (Fin 12 × Fin 16) :=
  [(5, 15), (4, 15), (4, 14), (3, 14), (2, 14), (2, 15), (1, 15), (0, 15),
  (0, 14), (0, 13), (1, 13), (1, 12), (1, 11), (0, 11), (0, 10), (0, 9),
  (0, 8), (0, 7), (0, 6), (0, 5), (1, 5), (1, 4), (1, 3), (0, 3),
  (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (3, 2),
  (4, 2), (4, 1), (5, 1), (5, 0), (6, 0), (7, 0), (7, 1), (7, 2),
  (6, 2), (6, 3), (5, 3), (5, 4), (4, 4), (3, 4), (3, 5), (3, 6),
  (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (3, 10), (3, 11), (3, 12),
  (4, 12), (5, 12), (5, 13), (6, 13), (6, 14), (7, 14), (7, 15), (8, 15),
  (9, 15), (10, 15), (11, 15), (11, 14), (11, 13), (10, 13), (9, 13), (8, 13),
  (8, 12), (7, 12), (7, 11), (6, 11), (6, 10), (5, 10), (5, 9), (4, 9),
  (4, 8), (4, 7), (5, 7), (5, 6), (6, 6), (6, 5), (7, 5), (7, 4),
  (8, 4), (8, 3), (9, 3), (9, 2), (9, 1), (9, 0), (10, 0), (11, 0),
  (11, 1), (11, 2), (11, 3), (11, 4), (10, 4), (10, 5), (9, 5), (9, 6),
  (8, 6), (8, 7), (7, 7), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10),
  (9, 11), (10, 11), (11, 11), (11, 10), (11, 9), (10, 9), (10, 8), (10, 7),
  (11, 7), (11, 6)]

def rank_16 : Fin 12 × Fin 16 → ℕ :=
  rankAt 1983689638205668091228956043983629754044004553059768695918231169500714820043544775179166120190047504627495619095722322217887801524619167469126630352221293564098448896599357835439415190332000227237346084803808396727597991499056133925011812343716241189282739565362541429306716661336323694996226136441170410142380828386295591592902694368770746897094072689131341911368437093147915796396971357871363827488560602238696180367503522293770600311429424262143358185257066355154016621078146057059177490843386982253372968751053682715

structure Verify_16 where
  indexed : ∀ i : Fin witness_16.length, rank_16 (witness_16.get i) = i.val + 1
  chain : witness_16.IsChain Adj
  localGrid : rankGridSafe rank_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def verified_16 : Verify_16 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem lower_16 : 122 ≤ a 16 := by
  have hs : IsSnake witness_16 :=
    isSnake_of_rank verified_16.indexed verified_16.chain verified_16.localGrid
  exact le_csSup
    ⟨192, by
      rintro _ ⟨l, hl, rfl⟩
      have hc := Fintype.card_le_of_injective _ (List.nodup_iff_injective_get.mp hl.1)
      simpa using hc⟩
    ⟨witness_16, hs, rfl⟩

def witness_18 : List (Fin 12 × Fin 18) :=
  [(0, 5), (0, 4), (1, 4), (1, 3), (1, 2), (0, 2), (0, 1), (0, 0),
  (1, 0), (2, 0), (2, 1), (3, 1), (4, 1), (4, 0), (5, 0), (6, 0),
  (7, 0), (7, 1), (7, 2), (6, 2), (5, 2), (5, 3), (4, 3), (3, 3),
  (3, 4), (3, 5), (2, 5), (2, 6), (1, 6), (1, 7), (0, 7), (0, 8),
  (0, 9), (1, 9), (2, 9), (2, 8), (3, 8), (3, 7), (4, 7), (4, 6),
  (5, 6), (5, 5), (6, 5), (6, 4), (7, 4), (8, 4), (8, 3), (9, 3),
  (9, 2), (9, 1), (9, 0), (10, 0), (11, 0), (11, 1), (11, 2), (11, 3),
  (11, 4), (10, 4), (10, 5), (9, 5), (9, 6), (8, 6), (7, 6), (7, 7),
  (6, 7), (6, 8), (5, 8), (5, 9), (4, 9), (4, 10), (3, 10), (3, 11),
  (2, 11), (1, 11), (1, 12), (0, 12), (0, 13), (0, 14), (0, 15), (0, 16),
  (0, 17), (1, 17), (2, 17), (3, 17), (4, 17), (5, 17), (6, 17), (6, 16),
  (7, 16), (8, 16), (8, 17), (9, 17), (10, 17), (11, 17), (11, 16), (11, 15),
  (10, 15), (9, 15), (9, 14), (9, 13), (10, 13), (10, 12), (11, 12), (11, 11),
  (11, 10), (10, 10), (9, 10), (9, 11), (8, 11), (8, 12), (7, 12), (7, 13),
  (7, 14), (6, 14), (5, 14), (5, 15), (4, 15), (3, 15), (2, 15), (2, 14),
  (2, 13), (3, 13), (4, 13), (4, 12), (5, 12), (5, 11), (6, 11), (6, 10),
  (7, 10), (7, 9), (8, 9), (8, 8), (9, 8), (10, 8), (11, 8), (11, 7),
  (11, 6)]

def rank_18 : Fin 12 × Fin 18 → ℕ :=
  rankAt 293095724150953254484976171071826735472611223653572155918813206320840433801046168279772987931997997819049770677128566973013985394840353742296911956364883632569587689712880678472801783505105718267740519604552146281099143347273275029320083141916308435494622709759316683110240305868519232693205017064289126197781369453559251512600115457878052850010798458017292406752315987007891104206437318666718035109788612879725501160344198542198482062896244384968850423105565448503410213151685106244393105181871853827860460054130767805950898485088332760168776647441494649621926540902506561479027200520

structure Verify_18 where
  indexed : ∀ i : Fin witness_18.length, rank_18 (witness_18.get i) = i.val + 1
  chain : witness_18.IsChain Adj
  localGrid : rankGridSafe rank_18

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def verified_18 : Verify_18 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem lower_18 : 137 ≤ a 18 := by
  have hs : IsSnake witness_18 :=
    isSnake_of_rank verified_18.indexed verified_18.chain verified_18.localGrid
  exact le_csSup
    ⟨216, by
      rintro _ ⟨l, hl, rfl⟩
      have hc := Fintype.card_le_of_injective _ (List.nodup_iff_injective_get.mp hl.1)
      simpa using hc⟩
    ⟨witness_18, hs, rfl⟩

def witness_19 : List (Fin 12 × Fin 19) :=
  [(5, 18), (4, 18), (4, 17), (3, 17), (2, 17), (2, 18), (1, 18), (0, 18),
  (0, 17), (0, 16), (1, 16), (1, 15), (1, 14), (0, 14), (0, 13), (0, 12),
  (1, 12), (2, 12), (2, 13), (3, 13), (3, 14), (3, 15), (4, 15), (5, 15),
  (5, 16), (6, 16), (6, 17), (7, 17), (7, 18), (8, 18), (9, 18), (10, 18),
  (11, 18), (11, 17), (11, 16), (10, 16), (9, 16), (8, 16), (8, 15), (7, 15),
  (7, 14), (6, 14), (6, 13), (5, 13), (5, 12), (4, 12), (4, 11), (3, 11),
  (3, 10), (2, 10), (1, 10), (0, 10), (0, 9), (0, 8), (1, 8), (1, 7),
  (1, 6), (0, 6), (0, 5), (0, 4), (1, 4), (2, 4), (2, 5), (3, 5),
  (3, 6), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9), (5, 10), (6, 10),
  (6, 11), (7, 11), (7, 12), (8, 12), (8, 13), (9, 13), (9, 14), (10, 14),
  (11, 14), (11, 13), (11, 12), (11, 11), (11, 10), (10, 10), (9, 10), (8, 10),
  (8, 9), (7, 9), (7, 8), (6, 8), (6, 7), (5, 7), (5, 6), (5, 5),
  (5, 4), (4, 4), (4, 3), (3, 3), (3, 2), (2, 2), (1, 2), (0, 2),
  (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (4, 1), (5, 1),
  (5, 2), (6, 2), (6, 3), (7, 3), (7, 4), (7, 5), (7, 6), (8, 6),
  (8, 7), (9, 7), (9, 8), (10, 8), (11, 8), (11, 7), (11, 6), (11, 5),
  (10, 5), (9, 5), (9, 4), (9, 3), (10, 3), (11, 3), (11, 2), (11, 1),
  (11, 0), (10, 0), (9, 0), (9, 1), (8, 1), (7, 1), (7, 0), (6, 0)]

def rank_19 : Fin 12 × Fin 19 → ℕ :=
  rankAt 33390151316787730744196752871873231600156915124007350794540954774360735129490135428345643255324092129896388393530048760571128739933923910680766889238331703045338111413788073632791119782557092112028054588620071607582163960924134694842326644619893128879407240976766054997579515563024336749793896105028593044262146028678733941444223402259399495991094518789846528524666894739289188207233180967173013469433755225389178543820690654553002363015415889738220941199690493240574971881568921933748009095919941505529128991553398637350019867674577708286334776809070651963733184028596025558351774140830254040986804781772744976029290

structure Verify_19 where
  indexed : ∀ i : Fin witness_19.length, rank_19 (witness_19.get i) = i.val + 1
  chain : witness_19.IsChain Adj
  localGrid : rankGridSafe rank_19

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def verified_19 : Verify_19 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem lower_19 : 144 ≤ a 19 := by
  have hs : IsSnake witness_19 :=
    isSnake_of_rank verified_19.indexed verified_19.chain verified_19.localGrid
  exact le_csSup
    ⟨228, by
      rintro _ ⟨l, hl, rfl⟩
      have hc := Fintype.card_le_of_injective _ (List.nodup_iff_injective_get.mp hl.1)
      simpa using hc⟩
    ⟨witness_19, hs, rfl⟩

def witness_22 : List (Fin 12 × Fin 22) :=
  [(5, 21), (4, 21), (4, 20), (3, 20), (2, 20), (2, 21), (1, 21), (0, 21),
  (0, 20), (0, 19), (1, 19), (1, 18), (1, 17), (0, 17), (0, 16), (0, 15),
  (0, 14), (0, 13), (1, 13), (1, 12), (1, 11), (0, 11), (0, 10), (0, 9),
  (1, 9), (2, 9), (3, 9), (3, 8), (4, 8), (4, 7), (5, 7), (5, 6),
  (6, 6), (6, 5), (7, 5), (7, 4), (8, 4), (9, 4), (9, 3), (9, 2),
  (8, 2), (7, 2), (6, 2), (6, 3), (5, 3), (5, 4), (4, 4), (4, 5),
  (3, 5), (3, 6), (2, 6), (2, 7), (1, 7), (0, 7), (0, 6), (0, 5),
  (1, 5), (1, 4), (2, 4), (2, 3), (2, 2), (1, 2), (0, 2), (0, 1),
  (0, 0), (1, 0), (2, 0), (3, 0), (3, 1), (4, 1), (5, 1), (5, 0),
  (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (10, 1), (11, 1), (11, 2),
  (11, 3), (11, 4), (11, 5), (10, 5), (10, 6), (9, 6), (8, 6), (8, 7),
  (7, 7), (7, 8), (6, 8), (6, 9), (5, 9), (5, 10), (4, 10), (4, 11),
  (3, 11), (3, 12), (3, 13), (3, 14), (2, 14), (2, 15), (2, 16), (3, 16),
  (3, 17), (3, 18), (4, 18), (5, 18), (5, 19), (6, 19), (6, 20), (7, 20),
  (7, 21), (8, 21), (9, 21), (10, 21), (11, 21), (11, 20), (11, 19), (10, 19),
  (9, 19), (8, 19), (8, 18), (7, 18), (7, 17), (6, 17), (6, 16), (5, 16),
  (5, 15), (5, 14), (5, 13), (5, 12), (6, 12), (6, 11), (7, 11), (7, 10),
  (8, 10), (8, 9), (9, 9), (9, 8), (10, 8), (11, 8), (11, 9), (11, 10),
  (10, 10), (10, 11), (9, 11), (9, 12), (8, 12), (8, 13), (7, 13), (7, 14),
  (7, 15), (8, 15), (8, 16), (9, 16), (9, 17), (10, 17), (11, 17), (11, 16),
  (11, 15), (10, 15), (10, 14), (10, 13), (11, 13), (11, 12)]

def rank_22 : Fin 12 × Fin 22 → ℕ :=
  rankAt 4046014130056194623544197950569384681484192590929594821149877174061710303255702547145861453635971364291377401120412699198075762533943410399130793614613781882576103417862444923210674162714577655783701237158105132709109546353347237406347315920723321662275082663529001744161176567932052919253221939720819288716479339440268583660025048694119748871692697776279630252700651235609422961801418193894623685022744695288032368729685630470880172022604699594488211798594893640429616296220718838371845752604765236376220202936482684420025683042710738130858773614941521450334557714258682359246459065440851515695098918595707629961857117707654009464921576568695670856102443228290824629122574864513323329285007161756667947811418702913

structure Verify_22 where
  indexed : ∀ i : Fin witness_22.length, rank_22 (witness_22.get i) = i.val + 1
  chain : witness_22.IsChain Adj
  localGrid : rankGridSafe rank_22

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def verified_22 : Verify_22 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem lower_22 : 166 ≤ a 22 := by
  have hs : IsSnake witness_22 :=
    isSnake_of_rank verified_22.indexed verified_22.chain verified_22.localGrid
  exact le_csSup
    ⟨264, by
      rintro _ ⟨l, hl, rfl⟩
      have hc := Fintype.card_le_of_injective _ (List.nodup_iff_injective_get.mp hl.1)
      simpa using hc⟩
    ⟨witness_22, hs, rfl⟩

def witness_24 : List (Fin 12 × Fin 24) :=
  [(5, 23), (4, 23), (4, 22), (3, 22), (2, 22), (2, 23), (1, 23), (0, 23),
  (0, 22), (0, 21), (1, 21), (1, 20), (1, 19), (0, 19), (0, 18), (0, 17),
  (1, 17), (2, 17), (2, 18), (3, 18), (3, 19), (3, 20), (4, 20), (5, 20),
  (5, 21), (6, 21), (6, 22), (7, 22), (7, 23), (8, 23), (9, 23), (10, 23),
  (11, 23), (11, 22), (11, 21), (10, 21), (9, 21), (8, 21), (8, 20), (7, 20),
  (7, 19), (6, 19), (6, 18), (5, 18), (5, 17), (4, 17), (4, 16), (3, 16),
  (3, 15), (2, 15), (2, 14), (1, 14), (1, 13), (0, 13), (0, 12), (0, 11),
  (1, 11), (2, 11), (2, 12), (3, 12), (3, 13), (4, 13), (4, 14), (5, 14),
  (5, 15), (6, 15), (6, 16), (7, 16), (7, 17), (8, 17), (8, 18), (9, 18),
  (9, 19), (10, 19), (11, 19), (11, 18), (11, 17), (11, 16), (10, 16), (9, 16),
  (9, 15), (8, 15), (8, 14), (7, 14), (7, 13), (6, 13), (6, 12), (5, 12),
  (5, 11), (4, 11), (4, 10), (3, 10), (3, 9), (2, 9), (1, 9), (0, 9),
  (0, 8), (0, 7), (1, 7), (1, 6), (1, 5), (0, 5), (0, 4), (0, 3),
  (0, 2), (0, 1), (1, 1), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0),
  (5, 1), (6, 1), (7, 1), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0),
  (11, 1), (11, 2), (10, 2), (9, 2), (8, 2), (8, 3), (7, 3), (7, 4),
  (7, 5), (8, 5), (9, 5), (9, 4), (10, 4), (11, 4), (11, 5), (11, 6),
  (10, 6), (10, 7), (10, 8), (11, 8), (11, 9), (11, 10), (10, 10), (9, 10),
  (9, 9), (8, 9), (8, 8), (7, 8), (7, 7), (6, 7), (6, 6), (5, 6),
  (5, 5), (5, 4), (5, 3), (4, 3), (4, 2), (3, 2), (2, 2), (2, 3),
  (2, 4), (3, 4), (3, 5), (3, 6), (3, 7), (4, 7), (4, 8), (5, 8),
  (5, 9), (6, 9), (6, 10), (7, 10), (7, 11), (8, 11), (8, 12), (9, 12),
  (10, 12), (11, 12), (11, 13), (11, 14), (10, 14)]

def rank_24 : Fin 12 × Fin 24 → ℕ :=
  rankAt 120175529888784796025440233253788551442401627582509069737557680787458738882314519897561094531915058460124755651753580978082322078160391226385522513165339511398116614064706171502648662359092637403628059377304798934604270212456958887173051631704368862247025875715123925303777228073167026930344213645220986952817075049344242521295280034290589870449315704536244660373990598189727114556176927851670487528601193859399016502331649558010478271400791221036985632395873678060117627377574350419647387262917686835010208841685012400708802866949197251979217683086007536275194131860571934233114833749711283011997155001541606287887346330806127810383738696358828913475101163596193275770822114919193525860931774065775248403045986603263738139895462857022031893277991506068076105203867250875172182016

structure Verify_24 where
  indexed : ∀ i : Fin witness_24.length, rank_24 (witness_24.get i) = i.val + 1
  chain : witness_24.IsChain Adj
  localGrid : rankGridSafe rank_24

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def verified_24 : Verify_24 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem lower_24 : 181 ≤ a 24 := by
  have hs : IsSnake witness_24 :=
    isSnake_of_rank verified_24.indexed verified_24.chain verified_24.localGrid
  exact le_csSup
    ⟨288, by
      rintro _ ⟨l, hl, rfl⟩
      have hc := Fintype.card_le_of_injective _ (List.nodup_iff_injective_get.mp hl.1)
      simpa using hc⟩
    ⟨witness_24, hs, rfl⟩

def witness_25 : List (Fin 12 × Fin 25) :=
  [(5, 24), (4, 24), (4, 23), (3, 23), (2, 23), (2, 24), (1, 24), (0, 24),
  (0, 23), (0, 22), (1, 22), (1, 21), (1, 20), (0, 20), (0, 19), (0, 18),
  (0, 17), (0, 16), (1, 16), (1, 15), (1, 14), (0, 14), (0, 13), (0, 12),
  (1, 12), (2, 12), (3, 12), (3, 11), (4, 11), (4, 10), (5, 10), (5, 9),
  (6, 9), (6, 8), (7, 8), (7, 7), (8, 7), (8, 6), (8, 5), (8, 4),
  (9, 4), (9, 3), (9, 2), (8, 2), (7, 2), (7, 3), (6, 3), (6, 4),
  (6, 5), (6, 6), (5, 6), (5, 7), (4, 7), (4, 8), (3, 8), (3, 9),
  (2, 9), (2, 10), (1, 10), (0, 10), (0, 9), (0, 8), (1, 8), (1, 7),
  (1, 6), (0, 6), (0, 5), (0, 4), (1, 4), (2, 4), (2, 5), (3, 5),
  (4, 5), (4, 4), (4, 3), (3, 3), (3, 2), (2, 2), (1, 2), (0, 2),
  (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (4, 1), (5, 1),
  (6, 1), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (10, 1), (11, 1),
  (11, 2), (11, 3), (11, 4), (11, 5), (10, 5), (10, 6), (10, 7), (11, 7),
  (11, 8), (11, 9), (10, 9), (9, 9), (8, 9), (8, 10), (7, 10), (7, 11),
  (6, 11), (6, 12), (5, 12), (5, 13), (4, 13), (4, 14), (3, 14), (3, 15),
  (3, 16), (3, 17), (2, 17), (2, 18), (2, 19), (3, 19), (3, 20), (3, 21),
  (4, 21), (5, 21), (5, 22), (6, 22), (6, 23), (7, 23), (7, 24), (8, 24),
  (9, 24), (10, 24), (11, 24), (11, 23), (11, 22), (10, 22), (9, 22), (8, 22),
  (8, 21), (7, 21), (7, 20), (6, 20), (6, 19), (5, 19), (5, 18), (5, 17),
  (5, 16), (5, 15), (6, 15), (6, 14), (7, 14), (7, 13), (8, 13), (8, 12),
  (9, 12), (9, 11), (10, 11), (11, 11), (11, 12), (11, 13), (10, 13), (10, 14),
  (9, 14), (9, 15), (8, 15), (8, 16), (7, 16), (7, 17), (7, 18), (8, 18),
  (8, 19), (9, 19), (9, 20), (10, 20), (11, 20), (11, 19), (11, 18), (10, 18),
  (10, 17), (10, 16), (11, 16), (11, 15)]

def rank_25 : Fin 12 × Fin 25 → ℕ :=
  rankAt 164276740989546171888938113970107602316114983341089591946055874898281145916642324223032164828148601416689165806842658605615906794413034438519018209437858494425260568110478438868479464084571860197295252151447722202116657838606442253207371802725795300805996816479183394525597144178709984440871669500327930623734146748387295410452447485268141516923387409211041719113116162569948210632841228213787390381581141042492928414119378294209950369842493208041688773427233826479253694255831085386780903857800874650016085094153906931414700798903531642154774154322469601015274967675982287867456277737517569966320719537798606074959339546609576638131577933139822741587846605789600036223259275186795923909929558906920667665021271431829291971330362810580470745770080481276881797252379525873859363080361678739977886751800473980806738

structure Verify_25 where
  indexed : ∀ i : Fin witness_25.length, rank_25 (witness_25.get i) = i.val + 1
  chain : witness_25.IsChain Adj
  localGrid : rankGridSafe rank_25

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def verified_25 : Verify_25 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem lower_25 : 188 ≤ a 25 := by
  have hs : IsSnake witness_25 :=
    isSnake_of_rank verified_25.indexed verified_25.chain verified_25.localGrid
  exact le_csSup
    ⟨300, by
      rintro _ ⟨l, hl, rfl⟩
      have hc := Fintype.card_le_of_injective _ (List.nodup_iff_injective_get.mp hl.1)
      simpa using hc⟩
    ⟨witness_25, hs, rfl⟩

def witness_28 : List (Fin 12 × Fin 28) :=
  [(5, 27), (4, 27), (4, 26), (3, 26), (2, 26), (2, 27), (1, 27), (0, 27),
  (0, 26), (0, 25), (1, 25), (1, 24), (1, 23), (0, 23), (0, 22), (0, 21),
  (0, 20), (0, 19), (1, 19), (1, 18), (1, 17), (0, 17), (0, 16), (0, 15),
  (1, 15), (2, 15), (3, 15), (3, 14), (4, 14), (4, 13), (5, 13), (5, 12),
  (6, 12), (6, 11), (7, 11), (7, 10), (8, 10), (8, 9), (9, 9), (9, 8),
  (9, 7), (8, 7), (7, 7), (7, 8), (6, 8), (6, 9), (5, 9), (5, 10),
  (4, 10), (4, 11), (3, 11), (3, 12), (2, 12), (2, 13), (1, 13), (0, 13),
  (0, 12), (0, 11), (1, 11), (1, 10), (1, 9), (0, 9), (0, 8), (0, 7),
  (0, 6), (0, 5), (1, 5), (1, 4), (1, 3), (0, 3), (0, 2), (0, 1),
  (0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (3, 2), (4, 2), (4, 1),
  (5, 1), (5, 0), (6, 0), (7, 0), (7, 1), (7, 2), (6, 2), (6, 3),
  (5, 3), (5, 4), (4, 4), (3, 4), (3, 5), (3, 6), (2, 6), (2, 7),
  (2, 8), (3, 8), (4, 8), (4, 7), (5, 7), (5, 6), (6, 6), (6, 5),
  (7, 5), (8, 5), (8, 4), (8, 3), (9, 3), (9, 2), (9, 1), (9, 0),
  (10, 0), (11, 0), (11, 1), (11, 2), (11, 3), (11, 4), (10, 4), (10, 5),
  (10, 6), (11, 6), (11, 7), (11, 8), (11, 9), (11, 10), (10, 10), (10, 11),
  (9, 11), (9, 12), (8, 12), (8, 13), (7, 13), (7, 14), (6, 14), (6, 15),
  (5, 15), (5, 16), (4, 16), (4, 17), (3, 17), (3, 18), (3, 19), (3, 20),
  (2, 20), (2, 21), (2, 22), (3, 22), (3, 23), (3, 24), (4, 24), (5, 24),
  (5, 25), (6, 25), (6, 26), (7, 26), (7, 27), (8, 27), (9, 27), (10, 27),
  (11, 27), (11, 26), (11, 25), (10, 25), (9, 25), (8, 25), (8, 24), (7, 24),
  (7, 23), (6, 23), (6, 22), (5, 22), (5, 21), (5, 20), (5, 19), (5, 18),
  (6, 18), (6, 17), (7, 17), (7, 16), (8, 16), (8, 15), (9, 15), (9, 14),
  (10, 14), (11, 14), (11, 15), (11, 16), (10, 16), (10, 17), (9, 17), (9, 18),
  (8, 18), (8, 19), (7, 19), (7, 20), (7, 21), (8, 21), (8, 22), (9, 22),
  (9, 23), (10, 23), (11, 23), (11, 22), (11, 21), (10, 21), (10, 20), (10, 19),
  (11, 19), (11, 18)]

def rank_28 : Fin 12 × Fin 28 → ℕ :=
  rankAt 6502892652975170971372691853736365478347926789094929858534921753600626433850267923538321688968120000927419771506821665678601582025372644581962409834273333062440422182395317873925506315721106197382090103080909604266614507813393667136804464787650278738170812707835583968117839242332185203803620029195447806285518309511197617557848737744746341268449151483382393954226610278855134848316520020443934234697661608957673148903396049026745199249561933232058992737021800234245473968141917277623358317941113680313923457327992611477797129904105681696924798020099612640296854014577032912277807066818102151852142731051730569227674405537217781852016014219166509243219958251934245821225510709191054939935863747162312000862605201912840614905456653602958834607700882447714234481831423056902329497618074849770811295361928409159945252844001374726489379515387360169204210550128048130149765892100095415041974858177544327583681516617

structure Verify_28 where
  indexed : ∀ i : Fin witness_28.length, rank_28 (witness_28.get i) = i.val + 1
  chain : witness_28.IsChain Adj
  localGrid : rankGridSafe rank_28

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def verified_28 : Verify_28 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem lower_28 : 210 ≤ a 28 := by
  have hs : IsSnake witness_28 :=
    isSnake_of_rank verified_28.indexed verified_28.chain verified_28.localGrid
  exact le_csSup
    ⟨336, by
      rintro _ ⟨l, hl, rfl⟩
      have hc := Fintype.card_le_of_injective _ (List.nodup_iff_injective_get.mp hl.1)
      simpa using hc⟩
    ⟨witness_28, hs, rfl⟩

def witness_31 : List (Fin 12 × Fin 31) :=
  [(5, 30), (4, 30), (4, 29), (3, 29), (2, 29), (2, 30), (1, 30), (0, 30),
  (0, 29), (0, 28), (1, 28), (1, 27), (1, 26), (0, 26), (0, 25), (0, 24),
  (0, 23), (0, 22), (1, 22), (1, 21), (1, 20), (0, 20), (0, 19), (0, 18),
  (1, 18), (2, 18), (3, 18), (3, 17), (4, 17), (4, 16), (5, 16), (5, 15),
  (6, 15), (6, 14), (6, 13), (6, 12), (6, 11), (5, 11), (5, 10), (4, 10),
  (4, 9), (3, 9), (2, 9), (2, 10), (2, 11), (3, 11), (3, 12), (4, 12),
  (4, 13), (4, 14), (3, 14), (3, 15), (2, 15), (2, 16), (1, 16), (0, 16),
  (0, 15), (0, 14), (1, 14), (1, 13), (1, 12), (0, 12), (0, 11), (0, 10),
  (0, 9), (0, 8), (1, 8), (1, 7), (1, 6), (0, 6), (0, 5), (0, 4),
  (1, 4), (2, 4), (2, 5), (3, 5), (3, 6), (3, 7), (4, 7), (5, 7),
  (5, 8), (6, 8), (6, 9), (7, 9), (7, 10), (8, 10), (8, 11), (8, 12),
  (8, 13), (9, 13), (9, 14), (9, 15), (8, 15), (8, 16), (7, 16), (7, 17),
  (6, 17), (6, 18), (5, 18), (5, 19), (4, 19), (4, 20), (3, 20), (3, 21),
  (3, 22), (3, 23), (2, 23), (2, 24), (2, 25), (3, 25), (3, 26), (3, 27),
  (4, 27), (5, 27), (5, 28), (6, 28), (6, 29), (7, 29), (7, 30), (8, 30),
  (9, 30), (10, 30), (11, 30), (11, 29), (11, 28), (10, 28), (9, 28), (8, 28),
  (8, 27), (7, 27), (7, 26), (6, 26), (6, 25), (5, 25), (5, 24), (5, 23),
  (5, 22), (5, 21), (6, 21), (6, 20), (7, 20), (7, 19), (8, 19), (9, 19),
  (9, 20), (9, 21), (8, 21), (8, 22), (7, 22), (7, 23), (7, 24), (8, 24),
  (8, 25), (9, 25), (9, 26), (10, 26), (11, 26), (11, 25), (11, 24), (10, 24),
  (10, 23), (10, 22), (11, 22), (11, 21), (11, 20), (11, 19), (11, 18), (10, 18),
  (10, 17), (10, 16), (11, 16), (11, 15), (11, 14), (11, 13), (11, 12), (10, 12),
  (10, 11), (10, 10), (11, 10), (11, 9), (11, 8), (10, 8), (9, 8), (8, 8),
  (8, 7), (7, 7), (7, 6), (6, 6), (6, 5), (5, 5), (5, 4), (4, 4),
  (4, 3), (3, 3), (3, 2), (2, 2), (1, 2), (0, 2), (0, 1), (0, 0),
  (1, 0), (2, 0), (3, 0), (4, 0), (4, 1), (5, 1), (5, 2), (6, 2),
  (6, 3), (7, 3), (7, 4), (8, 4), (8, 5), (9, 5), (9, 6), (10, 6),
  (11, 6), (11, 5), (11, 4), (10, 4), (10, 3), (10, 2), (11, 2), (11, 1),
  (11, 0), (10, 0), (9, 0), (9, 1), (8, 1), (7, 1), (7, 0), (6, 0)]

def rank_31 : Fin 12 × Fin 31 → ℕ :=
  rankAt 169786354861025111875551478850726813862761116501393535234963420003941691873020192022072328266898341763278881358819372267613696723834743737267835966586650247901339833150868284997736623802135284122791550722011479197772879835736676921842227252785698362307622270073276689241453609695062000110651037362823839921099500825420304441280443641106032611273551543712192375060078245735205310627384483841762119509662256435767407387749566102949545594449726676265949378299062247585953109750938753536328722052194563249003640351373712401983146297933712402722568985473162046812930500275320362142190779690141114776470117285828445161075927186084784033987795823623553750972991446221067714022417970529055469921030125566387855486717670188678557190225573301000079421227621308325450587895179328097660713083909442586606147735454011836458363114312159602483568811121894584683619312688186543709614400839915276129830730374533878535625401066680967869017085219232690047162274192279698174630359707780508963840267916320055556073318509892440776

structure Verify_31 where
  indexed : ∀ i : Fin witness_31.length, rank_31 (witness_31.get i) = i.val + 1
  chain : witness_31.IsChain Adj
  localGrid : rankGridSafe rank_31

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def verified_31 : Verify_31 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem lower_31 : 232 ≤ a 31 := by
  have hs : IsSnake witness_31 :=
    isSnake_of_rank verified_31.indexed verified_31.chain verified_31.localGrid
  exact le_csSup
    ⟨372, by
      rintro _ ⟨l, hl, rfl⟩
      have hc := Fintype.card_le_of_injective _ (List.nodup_iff_injective_get.mp hl.1)
      simpa using hc⟩
    ⟨witness_31, hs, rfl⟩

def witness_34 : List (Fin 12 × Fin 34) :=
  [(5, 33), (4, 33), (4, 32), (3, 32), (2, 32), (2, 33), (1, 33), (0, 33),
  (0, 32), (0, 31), (1, 31), (1, 30), (1, 29), (0, 29), (0, 28), (0, 27),
  (0, 26), (0, 25), (1, 25), (1, 24), (1, 23), (0, 23), (0, 22), (0, 21),
  (1, 21), (2, 21), (3, 21), (3, 20), (4, 20), (4, 19), (5, 19), (5, 18),
  (6, 18), (6, 17), (7, 17), (7, 16), (8, 16), (8, 15), (9, 15), (9, 14),
  (9, 13), (8, 13), (7, 13), (7, 14), (6, 14), (6, 15), (5, 15), (5, 16),
  (4, 16), (4, 17), (3, 17), (3, 18), (2, 18), (2, 19), (1, 19), (0, 19),
  (0, 18), (0, 17), (1, 17), (1, 16), (2, 16), (2, 15), (3, 15), (3, 14),
  (4, 14), (4, 13), (5, 13), (5, 12), (6, 12), (6, 11), (7, 11), (7, 10),
  (8, 10), (8, 9), (9, 9), (9, 8), (9, 7), (8, 7), (7, 7), (7, 8),
  (6, 8), (6, 9), (5, 9), (5, 10), (4, 10), (4, 11), (3, 11), (3, 12),
  (2, 12), (2, 13), (1, 13), (0, 13), (0, 12), (0, 11), (1, 11), (1, 10),
  (1, 9), (0, 9), (0, 8), (0, 7), (0, 6), (0, 5), (1, 5), (1, 4),
  (1, 3), (0, 3), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0), (2, 1),
  (2, 2), (3, 2), (4, 2), (4, 1), (5, 1), (5, 0), (6, 0), (7, 0),
  (7, 1), (7, 2), (6, 2), (6, 3), (5, 3), (5, 4), (4, 4), (3, 4),
  (3, 5), (3, 6), (2, 6), (2, 7), (2, 8), (3, 8), (4, 8), (4, 7),
  (5, 7), (5, 6), (6, 6), (6, 5), (7, 5), (8, 5), (8, 4), (8, 3),
  (9, 3), (9, 2), (9, 1), (9, 0), (10, 0), (11, 0), (11, 1), (11, 2),
  (11, 3), (11, 4), (10, 4), (10, 5), (10, 6), (11, 6), (11, 7), (11, 8),
  (11, 9), (11, 10), (10, 10), (10, 11), (10, 12), (11, 12), (11, 13), (11, 14),
  (11, 15), (11, 16), (10, 16), (10, 17), (9, 17), (9, 18), (8, 18), (8, 19),
  (7, 19), (7, 20), (6, 20), (6, 21), (5, 21), (5, 22), (4, 22), (4, 23),
  (3, 23), (3, 24), (3, 25), (3, 26), (2, 26), (2, 27), (2, 28), (3, 28),
  (3, 29), (3, 30), (4, 30), (5, 30), (5, 31), (6, 31), (6, 32), (7, 32),
  (7, 33), (8, 33), (9, 33), (10, 33), (11, 33), (11, 32), (11, 31), (10, 31),
  (9, 31), (8, 31), (8, 30), (7, 30), (7, 29), (6, 29), (6, 28), (5, 28),
  (5, 27), (5, 26), (5, 25), (5, 24), (6, 24), (6, 23), (7, 23), (7, 22),
  (8, 22), (8, 21), (9, 21), (9, 20), (10, 20), (11, 20), (11, 21), (11, 22),
  (10, 22), (10, 23), (9, 23), (9, 24), (8, 24), (8, 25), (7, 25), (7, 26),
  (7, 27), (8, 27), (8, 28), (9, 28), (9, 29), (10, 29), (11, 29), (11, 28),
  (11, 27), (10, 27), (10, 26), (10, 25), (11, 25), (11, 24)]

def rank_34 : Fin 12 × Fin 34 → ℕ :=
  rankAt 9671033623836398710954428183591576796981168223929202894584519772810909230568451158618252037467494434452682467112811268609374373652042150897778594105763365542626748795560372366315240020338013950118814702794013856082429134727175938299916794969845351107517305790142779918600086872491698479884355281747262550045831013499296587108098000872227921529231414105851016362432929410292975987033774366897430281402441019180419373585357976123876888586180367112875809110354333982034311470286263876375050971963173043142540551337100740378056304300067818644804080796257515869887582127079581147454238827134590135820171212722198065499521463714002218294681355021496831988959332467576235461958224097546968668661810601543359378806820075307836928275643484200601285239687116826896134182281711723525777339873702854129072450938906139075916053294663315068143352633440376612058978920996548251869666801156282727492526922371797263806895928244811164077671720814057544842602119270029220777456567423355822388996415982500446377645142282290537446989483836603468130489985099832867107536428457511348582224016894966287739043654932899008557669485

structure Verify_34 where
  indexed : ∀ i : Fin witness_34.length, rank_34 (witness_34.get i) = i.val + 1
  chain : witness_34.IsChain Adj
  localGrid : rankGridSafe rank_34

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def verified_34 : Verify_34 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem lower_34 : 254 ≤ a 34 := by
  have hs : IsSnake witness_34 :=
    isSnake_of_rank verified_34.indexed verified_34.chain verified_34.localGrid
  exact le_csSup
    ⟨408, by
      rintro _ ⟨l, hl, rfl⟩
      have hc := Fintype.card_le_of_injective _ (List.nodup_iff_injective_get.mp hl.1)
      simpa using hc⟩
    ⟨witness_34, hs, rfl⟩

def witness_37 : List (Fin 12 × Fin 37) :=
  [(5, 36), (4, 36), (4, 35), (3, 35), (2, 35), (2, 36), (1, 36), (0, 36),
  (0, 35), (0, 34), (1, 34), (1, 33), (1, 32), (0, 32), (0, 31), (0, 30),
  (0, 29), (0, 28), (1, 28), (1, 27), (1, 26), (0, 26), (0, 25), (0, 24),
  (1, 24), (2, 24), (3, 24), (3, 23), (4, 23), (4, 22), (5, 22), (5, 21),
  (6, 21), (6, 20), (7, 20), (7, 19), (8, 19), (8, 18), (9, 18), (9, 17),
  (9, 16), (8, 16), (7, 16), (7, 17), (6, 17), (6, 18), (5, 18), (5, 19),
  (4, 19), (4, 20), (3, 20), (3, 21), (2, 21), (2, 22), (1, 22), (0, 22),
  (0, 21), (0, 20), (1, 20), (1, 19), (1, 18), (0, 18), (0, 17), (0, 16),
  (0, 15), (0, 14), (0, 13), (1, 13), (1, 12), (2, 12), (3, 12), (3, 11),
  (4, 11), (4, 10), (5, 10), (5, 9), (6, 9), (6, 8), (7, 8), (7, 7),
  (8, 7), (8, 6), (8, 5), (8, 4), (9, 4), (9, 3), (9, 2), (8, 2),
  (7, 2), (7, 3), (6, 3), (6, 4), (6, 5), (6, 6), (5, 6), (5, 7),
  (4, 7), (4, 8), (3, 8), (3, 9), (2, 9), (2, 10), (1, 10), (0, 10),
  (0, 9), (0, 8), (1, 8), (1, 7), (1, 6), (0, 6), (0, 5), (0, 4),
  (1, 4), (2, 4), (2, 5), (3, 5), (4, 5), (4, 4), (4, 3), (3, 3),
  (3, 2), (2, 2), (1, 2), (0, 2), (0, 1), (0, 0), (1, 0), (2, 0),
  (3, 0), (4, 0), (4, 1), (5, 1), (6, 1), (6, 0), (7, 0), (8, 0),
  (9, 0), (10, 0), (10, 1), (11, 1), (11, 2), (11, 3), (11, 4), (11, 5),
  (10, 5), (10, 6), (10, 7), (11, 7), (11, 8), (11, 9), (10, 9), (9, 9),
  (8, 9), (8, 10), (7, 10), (7, 11), (6, 11), (6, 12), (5, 12), (5, 13),
  (4, 13), (4, 14), (3, 14), (2, 14), (2, 15), (2, 16), (2, 17), (3, 17),
  (4, 17), (4, 16), (5, 16), (5, 15), (6, 15), (6, 14), (7, 14), (8, 14),
  (8, 13), (8, 12), (9, 12), (9, 11), (10, 11), (11, 11), (11, 12), (11, 13),
  (10, 13), (10, 14), (10, 15), (11, 15), (11, 16), (11, 17), (11, 18), (11, 19),
  (10, 19), (10, 20), (9, 20), (9, 21), (8, 21), (8, 22), (7, 22), (7, 23),
  (6, 23), (6, 24), (5, 24), (5, 25), (4, 25), (4, 26), (3, 26), (3, 27),
  (3, 28), (3, 29), (2, 29), (2, 30), (2, 31), (3, 31), (3, 32), (3, 33),
  (4, 33), (5, 33), (5, 34), (6, 34), (6, 35), (7, 35), (7, 36), (8, 36),
  (9, 36), (10, 36), (11, 36), (11, 35), (11, 34), (10, 34), (9, 34), (8, 34),
  (8, 33), (7, 33), (7, 32), (6, 32), (6, 31), (5, 31), (5, 30), (5, 29),
  (5, 28), (5, 27), (6, 27), (6, 26), (7, 26), (7, 25), (8, 25), (8, 24),
  (9, 24), (9, 23), (10, 23), (11, 23), (11, 24), (11, 25), (10, 25), (10, 26),
  (9, 26), (9, 27), (8, 27), (8, 28), (7, 28), (7, 29), (7, 30), (8, 30),
  (8, 31), (9, 31), (9, 32), (10, 32), (11, 32), (11, 31), (11, 30), (10, 30),
  (10, 29), (10, 28), (11, 28), (11, 27)]

def rank_37 : Fin 12 × Fin 37 → ℕ :=
  rankAt 365985505813424202142949817217294721047469304949771600790457555976262804304031045438110479153827831452909509106406409589982999684775295750509181122879851798745399746470971837361887557527936519362179755964887080353643315502755127868193290678409549015944424627918973692281466044513835574941416639565085985752458240877908729963851062690733736135876458806184528642745762586728752248644499298444000986147512762363577954853087839282600138444333556571773250230220798830549787471886993127626443661900972890320898402185518340832188381693341678416288427709902300933562103242380267483274387735985958614425559639221409361870552531548158617970215761203747925713764066898254170780988305266700128765912279538553927063409258572329938274670919996889321326691854372658593093148506026019782359823060329542836610274908838332236115995979985274194525697034249101429461327759410851704446149750649102919135787597781510254419178484344928174027268567371759728602549843450429024225109341405137359351994758998139510687231744535418217607537249773551395218365983028936506956829731119070389373619941656984824790542361212743474485362442805253649862351374950002075994428699045983236764696191732838657047475139023088642838016562089229950

structure Verify_37 where
  indexed : ∀ i : Fin witness_37.length, rank_37 (witness_37.get i) = i.val + 1
  chain : witness_37.IsChain Adj
  localGrid : rankGridSafe rank_37

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def verified_37 : Verify_37 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem lower_37 : 276 ≤ a 37 := by
  have hs : IsSnake witness_37 :=
    isSnake_of_rank verified_37.indexed verified_37.chain verified_37.localGrid
  exact le_csSup
    ⟨444, by
      rintro _ ⟨l, hl, rfl⟩
      have hc := Fintype.card_le_of_injective _ (List.nodup_iff_injective_get.mp hl.1)
      simpa using hc⟩
    ⟨witness_37, hs, rfl⟩

def witness_43 : List (Fin 12 × Fin 43) :=
  [(5, 42), (4, 42), (4, 41), (3, 41), (2, 41), (2, 42), (1, 42), (0, 42),
  (0, 41), (0, 40), (1, 40), (1, 39), (1, 38), (0, 38), (0, 37), (0, 36),
  (0, 35), (0, 34), (1, 34), (1, 33), (1, 32), (0, 32), (0, 31), (0, 30),
  (1, 30), (2, 30), (3, 30), (3, 29), (4, 29), (4, 28), (5, 28), (5, 27),
  (6, 27), (6, 26), (7, 26), (7, 25), (8, 25), (8, 24), (9, 24), (9, 23),
  (9, 22), (8, 22), (7, 22), (7, 23), (6, 23), (6, 24), (5, 24), (5, 25),
  (4, 25), (4, 26), (3, 26), (3, 27), (2, 27), (2, 28), (1, 28), (0, 28),
  (0, 27), (0, 26), (1, 26), (1, 25), (2, 25), (2, 24), (3, 24), (3, 23),
  (4, 23), (4, 22), (5, 22), (5, 21), (6, 21), (6, 20), (7, 20), (7, 19),
  (8, 19), (8, 18), (9, 18), (9, 17), (9, 16), (8, 16), (7, 16), (7, 17),
  (6, 17), (6, 18), (5, 18), (5, 19), (4, 19), (4, 20), (3, 20), (3, 21),
  (2, 21), (2, 22), (1, 22), (0, 22), (0, 21), (0, 20), (1, 20), (1, 19),
  (1, 18), (0, 18), (0, 17), (0, 16), (0, 15), (0, 14), (0, 13), (1, 13),
  (1, 12), (2, 12), (3, 12), (3, 11), (4, 11), (4, 10), (5, 10), (5, 9),
  (6, 9), (6, 8), (7, 8), (7, 7), (8, 7), (8, 6), (8, 5), (8, 4),
  (9, 4), (9, 3), (9, 2), (8, 2), (7, 2), (7, 3), (6, 3), (6, 4),
  (6, 5), (6, 6), (5, 6), (5, 7), (4, 7), (4, 8), (3, 8), (3, 9),
  (2, 9), (2, 10), (1, 10), (0, 10), (0, 9), (0, 8), (1, 8), (1, 7),
  (1, 6), (0, 6), (0, 5), (0, 4), (1, 4), (2, 4), (2, 5), (3, 5),
  (4, 5), (4, 4), (4, 3), (3, 3), (3, 2), (2, 2), (1, 2), (0, 2),
  (0, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (4, 1), (5, 1),
  (6, 1), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (10, 1), (11, 1),
  (11, 2), (11, 3), (11, 4), (11, 5), (10, 5), (10, 6), (10, 7), (11, 7),
  (11, 8), (11, 9), (10, 9), (9, 9), (8, 9), (8, 10), (7, 10), (7, 11),
  (6, 11), (6, 12), (5, 12), (5, 13), (4, 13), (4, 14), (3, 14), (2, 14),
  (2, 15), (2, 16), (2, 17), (3, 17), (4, 17), (4, 16), (5, 16), (5, 15),
  (6, 15), (6, 14), (7, 14), (8, 14), (8, 13), (8, 12), (9, 12), (9, 11),
  (10, 11), (11, 11), (11, 12), (11, 13), (10, 13), (10, 14), (10, 15), (11, 15),
  (11, 16), (11, 17), (11, 18), (11, 19), (10, 19), (10, 20), (10, 21), (11, 21),
  (11, 22), (11, 23), (11, 24), (11, 25), (10, 25), (10, 26), (9, 26), (9, 27),
  (8, 27), (8, 28), (7, 28), (7, 29), (6, 29), (6, 30), (5, 30), (5, 31),
  (4, 31), (4, 32), (3, 32), (3, 33), (3, 34), (3, 35), (2, 35), (2, 36),
  (2, 37), (3, 37), (3, 38), (3, 39), (4, 39), (5, 39), (5, 40), (6, 40),
  (6, 41), (7, 41), (7, 42), (8, 42), (9, 42), (10, 42), (11, 42), (11, 41),
  (11, 40), (10, 40), (9, 40), (8, 40), (8, 39), (7, 39), (7, 38), (6, 38),
  (6, 37), (5, 37), (5, 36), (5, 35), (5, 34), (5, 33), (6, 33), (6, 32),
  (7, 32), (7, 31), (8, 31), (8, 30), (9, 30), (9, 29), (10, 29), (11, 29),
  (11, 30), (11, 31), (10, 31), (10, 32), (9, 32), (9, 33), (8, 33), (8, 34),
  (7, 34), (7, 35), (7, 36), (8, 36), (8, 37), (9, 37), (9, 38), (10, 38),
  (11, 38), (11, 37), (11, 36), (10, 36), (10, 35), (10, 34), (11, 34), (11, 33)]

def rank_43 : Fin 12 × Fin 43 → ℕ :=
  rankAt 510322971704710206213826704630388479985728045106856935712679182515125958540355490864506431936665838598446249054311789520399267121460412573775896500332855758806022179363627228506539626571091506235669379449577894279771422719611867716184151010823288560755025527863949473175454934072637216430384466073659706565289799930961253804727380612851821240876488740041591237166852332949436862627650461496393560111655227095983317140807050555226547868540343089523349289645868449745443333600126694984517532897338556141886530300188673279759178325929077906259134417376319419807643993696807046161467902132882517482204801160185142052534594707091196394494649968641034338880954227484117340281395206430775591536305002688729295857991533630365694676910696975227769264289773872043475307926805420929085172097891253917658186677479850293172504107429750069003349393810754627486190847760672552099507078219137218776764420922362102995690276240845195724018715967011130620684914760974277376155019313563220014760396802518776458836272707163333388497545918957508840177665074327165940329687474817447648733881640071717849257337622887102004143195672095071590643662651017000888264812116161234166829537576527829078533661341195055922802899397708706104212843812148140181165073118249662628194823347149420677965370130049039430399466689490459606662803984725613036469036766110963639298422190452785261585580849485116205716161682417066082736341599906

structure Verify_43 where
  indexed : ∀ i : Fin witness_43.length, rank_43 (witness_43.get i) = i.val + 1
  chain : witness_43.IsChain Adj
  localGrid : rankGridSafe rank_43

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def verified_43 : Verify_43 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem lower_43 : 320 ≤ a 43 := by
  have hs : IsSnake witness_43 :=
    isSnake_of_rank verified_43.indexed verified_43.chain verified_43.localGrid
  exact le_csSup
    ⟨516, by
      rintro _ ⟨l, hl, rfl⟩
      have hc := Fintype.card_le_of_injective _ (List.nodup_iff_injective_get.mp hl.1)
      simpa using hc⟩
    ⟨witness_43, hs, rfl⟩

theorem snake_adj_indices {n : ℕ} {l : List (Fin 12 × Fin n)} (hl : IsSnake l)
    (i j : Fin l.length) :
    Adj (l.get i) (l.get j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val :=
  hl.2 i.val j.val i.isLt j.isLt

theorem snake_no_four_cycle {n : ℕ} {l : List (Fin 12 × Fin n)} (hl : IsSnake l)
    {i j k m : Fin l.length} (hik : i ≠ k) (hjm : j ≠ m)
    (hij : Adj (l.get i) (l.get j)) (hjk : Adj (l.get j) (l.get k))
    (hkm : Adj (l.get k) (l.get m)) (hmi : Adj (l.get m) (l.get i)) : False := by
  have h₁ := (snake_adj_indices hl i j).mp hij
  have h₂ := (snake_adj_indices hl j k).mp hjk
  have h₃ := (snake_adj_indices hl k m).mp hkm
  have h₄ := (snake_adj_indices hl m i).mp hmi
  have hh₁ : i.val ≠ k.val := fun h => hik (Fin.ext h)
  have hh₂ : j.val ≠ m.val := fun h => hjm (Fin.ext h)
  omega

theorem snake_no_unit_square {n : ℕ} {l : List (Fin 12 × Fin n)} (hl : IsSnake l)
    {r c : ℕ} (hr : r + 1 < 12) (hc : c + 1 < n) :
    ¬ ((⟨r, by omega⟩ : Fin 12), (⟨c, by omega⟩ : Fin n)) ∈ l ∨
      ¬ ((⟨r + 1, hr⟩ : Fin 12), (⟨c, by omega⟩ : Fin n)) ∈ l ∨
      ¬ ((⟨r + 1, hr⟩ : Fin 12), (⟨c + 1, hc⟩ : Fin n)) ∈ l ∨
      ¬ ((⟨r, by omega⟩ : Fin 12), (⟨c + 1, hc⟩ : Fin n)) ∈ l := by
  by_contra! h
  obtain ⟨i, hi, ei⟩ := List.mem_iff_getElem.mp h.1
  obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.mp h.2.1
  obtain ⟨k, hk, ek⟩ := List.mem_iff_getElem.mp h.2.2.1
  obtain ⟨m, hm, em⟩ := List.mem_iff_getElem.mp h.2.2.2
  change l.get ⟨i, hi⟩ = _ at ei
  change l.get ⟨j, hj⟩ = _ at ej
  change l.get ⟨k, hk⟩ = _ at ek
  change l.get ⟨m, hm⟩ = _ at em
  apply snake_no_four_cycle hl (i := ⟨i, hi⟩) (j := ⟨j, hj⟩)
    (k := ⟨k, hk⟩) (m := ⟨m, hm⟩)
  · intro eq
    rw [eq, ek] at ei
    have he := congrArg (fun p : Fin 12 × Fin n => p.1.val) ei
    simp only at he
    omega
  · intro eq
    rw [eq, em] at ej
    have he := congrArg (fun p : Fin 12 × Fin n => p.1.val) ej
    simp only at he
    omega
  · rw [ei, ej]; exact Or.inr ⟨rfl, Or.inl rfl⟩
  · rw [ej, ek]; exact Or.inl ⟨rfl, Or.inl rfl⟩
  · rw [ek, em]; exact Or.inr ⟨rfl, Or.inr rfl⟩
  · rw [em, ei]; exact Or.inl ⟨rfl, Or.inr rfl⟩

def neighborIndices {n : ℕ} (l : List (Fin 12 × Fin n)) (i : Fin l.length) :
    Finset (Fin l.length) :=
  Finset.univ.filter fun j => Adj (l.get i) (l.get j)

theorem neighborIndices_card {n : ℕ} {l : List (Fin 12 × Fin n)} (hl : IsSnake l)
    (i : Fin l.length) : (neighborIndices l i).card =
      (if i.val = 0 then 0 else 1) + (if i.val + 1 < l.length then 1 else 0) := by
  classical
  let next : Finset (Fin l.length) :=
    if h : i.val + 1 < l.length then {⟨i.val+1, h⟩} else ∅
  let prev : Finset (Fin l.length) :=
    if i.val = 0 then ∅ else {⟨i.val-1, by have := i.isLt; omega⟩}
  have hnext (j : Fin l.length) : j ∈ next ↔ i.val+1 = j.val := by
    unfold next
    split
    · simp [Fin.ext_iff, eq_comm]
    · have := j.isLt
      simp only [Finset.notMem_empty, false_iff]
      omega
  have hprev (j : Fin l.length) : j ∈ prev ↔ j.val+1 = i.val := by
    unfold prev
    split
    · rename_i h
      simp [h]
    · rename_i h
      simp only [Finset.mem_singleton, Fin.ext_iff]
      omega
  have heq : neighborIndices l i = prev ∪ next := by
    ext j
    simp only [neighborIndices, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, hnext, hprev, snake_adj_indices hl i j, or_comm]
  have hd : Disjoint prev next := by
    refine Finset.disjoint_left.mpr ?_
    intro j hj hj'
    have := (hprev j).mp hj
    have := (hnext j).mp hj'
    omega
  rw [heq, Finset.card_union_of_disjoint hd]
  congr 1
  · unfold prev
    split <;> simp_all
  · unfold next
    split <;> simp_all


theorem snake_total_deficit {n : ℕ} {l : List (Fin 12 × Fin n)} (hl : IsSnake l)
    (hne : 0 < l.length) :
    ∑ i : Fin l.length, (2 - (neighborIndices l i).card) = 2 := by
  classical
  let first : Fin l.length := ⟨0, hne⟩
  let last : Fin l.length := ⟨l.length - 1, by omega⟩
  calc
    _ = ∑ i : Fin l.length,
        ((if i = first then 1 else 0) + (if i = last then 1 else 0)) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [neighborIndices_card hl]
      have hi := i.isLt
      simp only [Fin.ext_iff, first, last]
      split_ifs <;> omega
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp


theorem snake_no_closed_degree_two_set {n : ℕ} {l : List (Fin 12 × Fin n)}
    (hl : IsSnake l) (cells : Finset (Fin 12 × Fin n)) (hn : cells.Nonempty)
    (hmem : ∀ p ∈ cells, p ∈ l)
    (hdegree : ∀ p ∈ cells, ∃ q ∈ cells, ∃ r ∈ cells,
      q ≠ r ∧ Adj p q ∧ Adj p r) : False := by
  classical
  let indices := (Finset.univ : Finset (Fin l.length)).filter fun i => l.get i ∈ cells
  have hne : indices.Nonempty := by
    obtain ⟨p,hp⟩ := hn
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hmem p hp)
    exact ⟨⟨i,hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩
  let m := indices.max' hne
  have hm : m ∈ indices := Finset.max'_mem indices hne
  obtain ⟨q,hq,r,hr,hnqr,haq,har⟩ := hdegree (l.get m) (Finset.mem_filter.mp hm).2
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp (hmem q hq)
  obtain ⟨j,hj,er⟩ := List.mem_iff_getElem.mp (hmem r hr)
  let b : Fin l.length := ⟨i,hi⟩
  let c : Fin l.length := ⟨j,hj⟩
  have hb : l.get b = q := eq
  have hc : l.get c = r := er
  have hbi : b ∈ indices := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb.symm ▸ hq⟩
  have hci : c ∈ indices := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc.symm ▸ hr⟩
  have hbm : b.val ≤ m.val := Finset.le_max' indices b hbi
  have hcm : c.val ≤ m.val := Finset.le_max' indices c hci
  rw [← hb] at haq
  rw [← hc] at har
  have h₁ := (snake_adj_indices hl m b).mp haq
  have h₂ := (snake_adj_indices hl m c).mp har
  have hsame : b = c := Fin.ext (by omega)
  exact hnqr (hb.symm.trans (hsame ▸ hc))


def bitNat (b : Bool) : ℕ := if b then 1 else 0

abbrev GridOccupancy := ℤ → ℤ → Bool

def cellDegree (board : GridOccupancy) (r c : ℤ) : ℕ :=
  bitNat (board (r-1) c) + bitNat (board (r+1) c) +
    bitNat (board r (c-1)) + bitNat (board r (c+1))

def cellDeficit (board : GridOccupancy) (r c : ℤ) : ℕ :=
  if board r c then 2 - cellDegree board r c else 0

def degreeBound (board : GridOccupancy) : Prop :=
  ∀ r c, board r c = true → cellDegree board r c ≤ 2

def noSquares (board : GridOccupancy) : Prop :=
  ∀ r c, (board r c && board (r + 1) c && board r (c + 1) && board (r + 1) (c + 1)) = false

def rowSupport (board : GridOccupancy) : Prop :=
  ∀ r c, r < 0 ∨ 12 ≤ r → board r c = false

def columnSupport (board : GridOccupancy) (width : ℕ) : Prop :=
  ∀ r c, c < 0 ∨ (width : ℤ) ≤ c → board r c = false

theorem bitNat_le_one (b : Bool) : bitNat b ≤ 1 := by cases b <;> decide


def snakeBoard {n : ℕ} (l : List (Fin 12 × Fin n)) (r c : ℤ) : Bool :=
  if hr : 0 ≤ r ∧ r < 12 then
    if hc : 0 ≤ c ∧ c < (n : ℤ) then
      decide ((⟨r.toNat, by omega⟩, ⟨c.toNat, by omega⟩) ∈ l)
    else false
  else false

theorem snakeBoard_iff {n : ℕ} {l : List (Fin 12 × Fin n)} {r c : ℤ} :
    snakeBoard l r c = true ↔
      ∃ p ∈ l, (p.1.val : ℤ) = r ∧ (p.2.val : ℤ) = c := by
  unfold snakeBoard
  split_ifs with hr hc
  · simp only [decide_eq_true_eq]
    constructor
    · intro h
      refine ⟨_,h, ?_, ?_⟩
      · change (r.toNat : ℤ) = r
        omega
      · change (c.toNat : ℤ) = c
        omega
    rintro ⟨p, hp, hp₁, hp₂⟩
    have he : ((⟨r.toNat, by omega⟩, ⟨c.toNat, by omega⟩) : Fin 12 × Fin n) = p := by
      apply Prod.ext
      · exact Fin.ext (by change r.toNat = p.1.val; omega)
      · exact Fin.ext (by change c.toNat = p.2.val; omega)
    rw [he]
    exact hp
  · simp only [Bool.false_eq_true, false_iff]
    rintro ⟨p, hp, hp₁, hp₂⟩
    exact hc ⟨by omega, by have := p.2.isLt; omega⟩
  · simp only [Bool.false_eq_true, false_iff]
    rintro ⟨p, hp, hp₁, hp₂⟩
    exact hr ⟨by omega, by have := p.1.isLt; omega⟩

theorem snakeBoard_rowSupport {n : ℕ} (l : List (Fin 12 × Fin n)) :
    rowSupport (snakeBoard l) := by
  intro r c h
  unfold snakeBoard
  split_ifs <;> first | rfl | omega

theorem snakeBoard_columnSupport {n : ℕ} (l : List (Fin 12 × Fin n)) :
    columnSupport (snakeBoard l) n := by
  intro r c h
  unfold snakeBoard
  split_ifs <;> first | rfl | omega

theorem snakeBoard_noSquares {n : ℕ} {l : List (Fin 12 × Fin n)} (hl : IsSnake l) :
    noSquares (snakeBoard l) := by
  intro r c
  by_contra h
  have h₀ : (snakeBoard l r c && snakeBoard l (r + 1) c &&
      snakeBoard l r (c + 1) && snakeBoard l (r + 1) (c + 1)) = true := by
    exact Bool.eq_true_of_not_eq_false h
  simp only [Bool.and_eq_true] at h₀
  obtain ⟨p, hp, hp₁, hp₂⟩ := snakeBoard_iff.mp h₀.1.1.1
  obtain ⟨q, hq, hq₁, hq₂⟩ := snakeBoard_iff.mp h₀.1.1.2
  obtain ⟨u, hu, hu₁, hu₂⟩ := snakeBoard_iff.mp h₀.1.2
  obtain ⟨v, hv, hv₁, hv₂⟩ := snakeBoard_iff.mp h₀.2
  have hr : r.toNat + 1 < 12 := by have := q.1.isLt; omega
  have hc : c.toNat + 1 < n := by have := u.2.isLt; omega
  have e₁ : p = (⟨r.toNat, by omega⟩, ⟨c.toNat, by omega⟩) := by
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  have e₂ : q = (⟨r.toNat+1, hr⟩, ⟨c.toNat, by omega⟩) := by
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  have e₃ : u = (⟨r.toNat, by omega⟩, ⟨c.toNat+1, hc⟩) := by
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  have e₄ : v = (⟨r.toNat+1, hr⟩, ⟨c.toNat+1, hc⟩) := by
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  rw [e₁] at hp
  rw [e₂] at hq
  rw [e₃] at hu
  rw [e₄] at hv
  rcases snake_no_unit_square hl hr hc with hn | hn | hn | hn
  · exact hn hp
  · exact hn hq
  · exact hn hv
  · exact hn hu

def neighborCoordinate (r c : ℤ) (i : Fin 4) : ℤ × ℤ :=
  if i.val = 0 then (r-1,c)
  else if i.val = 1 then (r+1,c)
  else if i.val = 2 then (r,c-1)
  else (r,c+1)

theorem neighborCoordinate_injective (r c : ℤ) : Function.Injective (neighborCoordinate r c) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [neighborCoordinate] at h <;> omega)

theorem adjacent_of_neighborCoordinate {n : ℕ} (p q : Fin 12 × Fin n) {i : Fin 4}
    (h : ((q.1.val : ℤ), (q.2.val : ℤ)) = neighborCoordinate p.1.val p.2.val i) :
    Adj p q := by
  unfold Adj
  fin_cases i <;> norm_num [neighborCoordinate, Prod.mk.injEq] at h ⊢ <;> omega

def occupiedNeighbors (board : GridOccupancy) (r c : ℤ) : Finset (Fin 4) :=
  Finset.univ.filter fun i =>
    let p := neighborCoordinate r c i
    board p.1 p.2 = true

theorem occupiedNeighbors_card (board : GridOccupancy) (r c : ℤ) :
    (occupiedNeighbors board r c).card = cellDegree board r c := by
  rw [occupiedNeighbors, Finset.card_filter, Fin.sum_univ_four]
  unfold cellDegree
  norm_num [neighborCoordinate]
  rfl

theorem snakeBoard_degreeBound {n : ℕ} {l : List (Fin 12 × Fin n)} (hl : IsSnake l) :
    degreeBound (snakeBoard l) := by
  classical
  intro r c hb
  obtain ⟨p, hp, rfl, rfl⟩ := snakeBoard_iff.mp hb
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  let a : Fin l.length := ⟨i,hi⟩
  let r : ℤ := (l.get a).1.val
  let c : ℤ := (l.get a).2.val
  let s := occupiedNeighbors (snakeBoard l) r c
  have hfind (b : {x // x ∈ s}) : ∃ j : Fin l.length,
      (((l.get j).1.val : ℤ), ((l.get j).2.val : ℤ)) = neighborCoordinate r c b.val := by
    have h := b.property
    change _ ∈ occupiedNeighbors (snakeBoard l) r c at h
    simp only [occupiedNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at h
    obtain ⟨q, hq, hq₁, hq₂⟩ := snakeBoard_iff.mp h
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    exact ⟨⟨j,hj⟩, Prod.ext hq₁ hq₂⟩
  let f : {x // x ∈ s} → {j // j ∈ neighborIndices l a} := fun b =>
    ⟨(hfind b).choose, by
      simp only [neighborIndices, Finset.mem_filter, Finset.mem_univ, true_and]
      exact adjacent_of_neighborCoordinate _ _ (hfind b).choose_spec⟩
  have hf : Function.Injective f := by
    intro u v h
    have hh := congrArg Subtype.val h
    change (hfind u).choose = (hfind v).choose at hh
    apply Subtype.ext
    apply neighborCoordinate_injective r c
    rw [← (hfind u).choose_spec, hh, (hfind v).choose_spec]
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_coe] at hcard
  change cellDegree (snakeBoard l) r c ≤ 2
  rw [← occupiedNeighbors_card]
  exact hcard.trans (by rw [neighborIndices_card hl]; split_ifs <;> decide)


theorem snakeBoard_at_fin {n : ℕ} (l : List (Fin 12 × Fin n)) (p : Fin 12 × Fin n) :
    snakeBoard l p.1.val p.2.val = true ↔ p ∈ l := by
  rw [snakeBoard_iff]
  constructor
  · rintro ⟨q,hq,h₁,h₂⟩
    have he : q = p := Prod.ext (Fin.ext (by exact_mod_cast h₁)) (Fin.ext (by exact_mod_cast h₂))
    simpa [he] using hq
  · intro h
    exact ⟨p,h,rfl,rfl⟩

theorem snakeBoard_area {n : ℕ} {l : List (Fin 12 × Fin n)} (hl : IsSnake l) :
    ∑ p : Fin 12 × Fin n, bitNat (snakeBoard l p.1.val p.2.val) = l.length := by
  classical
  have H (p : Fin 12 × Fin n) : bitNat (snakeBoard l p.1.val p.2.val) =
      if p ∈ l.toFinset then 1 else 0 := by
    simp [bitNat, snakeBoard_at_fin]
  simp only [H, ← Finset.card_filter]
  have he : (Finset.univ.filter (fun p : Fin 12 × Fin n => p ∈ l.toFinset)) = l.toFinset := by
    ext
    simp
  rw [he, List.toFinset_card_of_nodup hl.1]

theorem exists_neighborCoordinate_of_adj {n : ℕ} {p q : Fin 12 × Fin n} (h : Adj p q) :
    ∃ i, (((q.1.val : ℤ), (q.2.val : ℤ))) = neighborCoordinate p.1.val p.2.val i := by
  rcases h with ⟨hr,hc|hc⟩ | ⟨hc,hr|hr⟩
  · refine ⟨(3 : Fin 4), ?_⟩
    norm_num [neighborCoordinate, Prod.mk.injEq]
    exact ⟨by omega,by omega⟩
  · refine ⟨(2 : Fin 4), ?_⟩
    norm_num [neighborCoordinate, Prod.mk.injEq]
    exact ⟨by omega,by omega⟩
  · refine ⟨(1 : Fin 4), ?_⟩
    norm_num [neighborCoordinate, Prod.mk.injEq]
    exact ⟨by omega,by omega⟩
  · refine ⟨(0 : Fin 4), ?_⟩
    norm_num [neighborCoordinate, Prod.mk.injEq]
    exact ⟨by omega,by omega⟩

theorem snakeBoard_degree_eq {n : ℕ} {l : List (Fin 12 × Fin n)} (hl : IsSnake l)
    (a : Fin l.length) :
    cellDegree (snakeBoard l) (l.get a).1.val (l.get a).2.val =
      (neighborIndices l a).card := by
  classical
  let r : ℤ := (l.get a).1.val
  let c : ℤ := (l.get a).2.val
  let s := occupiedNeighbors (snakeBoard l) r c
  have hfind (b : {x // x ∈ s}) : ∃ j : Fin l.length,
      (((l.get j).1.val : ℤ), ((l.get j).2.val : ℤ)) = neighborCoordinate r c b.val := by
    have h := b.property
    change _ ∈ occupiedNeighbors (snakeBoard l) r c at h
    simp only [occupiedNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at h
    obtain ⟨q, hq, hq₁, hq₂⟩ := snakeBoard_iff.mp h
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    exact ⟨⟨j,hj⟩, Prod.ext hq₁ hq₂⟩
  let f : {x // x ∈ s} → {j // j ∈ neighborIndices l a} := fun b =>
    ⟨(hfind b).choose, by
      simp only [neighborIndices, Finset.mem_filter, Finset.mem_univ, true_and]
      exact adjacent_of_neighborCoordinate _ _ (hfind b).choose_spec⟩
  have hinj : Function.Injective f := by
    intro u v h
    have hh := congrArg Subtype.val h
    change (hfind u).choose = (hfind v).choose at hh
    apply Subtype.ext
    apply neighborCoordinate_injective r c
    rw [← (hfind u).choose_spec, hh, (hfind v).choose_spec]
  have hsurj : Function.Surjective f := by
    intro j
    have hj := (Finset.mem_filter.mp j.property).2
    obtain ⟨b, hb⟩ := exists_neighborCoordinate_of_adj hj
    have hmem : b ∈ s := by
      simp only [s, occupiedNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hb]
      exact (snakeBoard_at_fin _ _).mpr (List.get_mem _ _)
    let i : {b // b ∈ s} := ⟨b,hmem⟩
    have he := (hfind i).choose_spec.trans hb.symm
    have heq : l.get (hfind i).choose = l.get j.val := by
      apply Prod.ext
      · exact Fin.ext (by simpa using congrArg Prod.fst he)
      · exact Fin.ext (by simpa using congrArg Prod.snd he)
    exact ⟨i, Subtype.ext ((List.nodup_iff_injective_get.mp hl.1) heq)⟩
  have hc := Fintype.card_congr (Equiv.ofBijective f ⟨hinj,hsurj⟩)
  simp only [Fintype.card_coe] at hc
  exact (occupiedNeighbors_card _ r c).symm.trans hc

theorem snakeBoard_sum_degree {n : ℕ} {l : List (Fin 12 × Fin n)} (hl : IsSnake l)
    (hne : 0 < l.length) :
    (∑ i : Fin l.length,
      cellDegree (snakeBoard l) (l.get i).1.val (l.get i).2.val) = 2*l.length-2 := by
  have heq : ∀ i : Fin l.length, (neighborIndices l i).card ≤ 2 := by
    intro i
    rw [neighborIndices_card hl]
    split_ifs <;> decide
  simp only [snakeBoard_degree_eq hl]
  have hs :
      (∑ i : Fin l.length, (neighborIndices l i).card) +
      (∑ i : Fin l.length, (2-(neighborIndices l i).card)) =
      ∑ _ : Fin l.length, (2 : ℕ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by have := heq i; omega
  rw [snake_total_deficit hl hne] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
  omega


theorem line_reverse_edges (f : ℤ → Bool) (n : ℕ)
    (hleft : f (-1) = false) (hright : f n = false) :
    (∑ i : Fin n, bitNat (f i.val) * bitNat (f ((i.val : ℤ)-1))) =
      ∑ i : Fin n, bitNat (f i.val) * bitNat (f ((i.val : ℤ)+1)) := by
  cases n with
  | zero => simp
  | succ n =>
    have hright' : f ((n : ℤ) + 1) = false := by simpa only [Nat.cast_succ] using hright
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => bitNat (f i) * bitNat (f ((i : ℤ)-1))),
      Fin.sum_univ_eq_sum_range (fun i : ℕ => bitNat (f i) * bitNat (f ((i : ℤ)+1))),
      Finset.sum_range_succ' (f := fun i => bitNat (f i) * bitNat (f ((i:ℤ)-1))),
      Finset.sum_range_succ (f := fun i => bitNat (f i) * bitNat (f ((i:ℤ)+1)))]
    simp only [Nat.cast_zero, zero_sub, hleft, bitNat, Bool.false_eq_true, ↓reduceIte, mul_zero,
      add_zero, zero_add, Nat.cast_succ, hright', Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm]

def gridIncoming (board : GridOccupancy) (r c : ℤ) : ℕ :=
  if board r c then bitNat (board r (c-1)) + bitNat (board (r-1) c) else 0

theorem grid_degree_twice_incoming (board : GridOccupancy) (n : ℕ)
    (hrs : rowSupport board) (hcs : columnSupport board n) :
    (∑ p : Fin 12 × Fin n, if board p.1.val p.2.val then cellDegree board p.1.val p.2.val else 0) =
      2 * ∑ p : Fin 12 × Fin n, gridIncoming board p.1.val p.2.val := by
  classical
  let N : Fin 12 × Fin n → ℕ := fun p =>
    bitNat (board p.1.val p.2.val) * bitNat (board ((p.1.val : ℤ)-1) p.2.val)
  let S : Fin 12 × Fin n → ℕ := fun p =>
    bitNat (board p.1.val p.2.val) * bitNat (board ((p.1.val : ℤ)+1) p.2.val)
  let W : Fin 12 × Fin n → ℕ := fun p =>
    bitNat (board p.1.val p.2.val) * bitNat (board p.1.val ((p.2.val : ℤ)-1))
  let E : Fin 12 × Fin n → ℕ := fun p =>
    bitNat (board p.1.val p.2.val) * bitNat (board p.1.val ((p.2.val : ℤ)+1))
  have hv : ∑ p, N p = ∑ p, S p := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm (f := fun r c => N (r,c)), Finset.sum_comm (f := fun r c => S (r,c))]
    apply Finset.sum_congr rfl
    intro c _
    exact line_reverse_edges (fun r => board r c.val) 12
      (hrs (-1) _ (Or.inl (by decide))) (hrs 12 _ (Or.inr (by decide)))
  have hh : ∑ p, W p = ∑ p, E p := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro r _
    exact line_reverse_edges (board r.val) n
      (hcs _ (-1) (Or.inl (by decide))) (hcs _ n (Or.inr le_rfl))
  have h₁ (p : Fin 12 × Fin n) :
      (if board p.1.val p.2.val then cellDegree board p.1.val p.2.val else 0) =
      N p + S p + W p + E p := by
    cases h : board p.1.val p.2.val <;>
      simp [h, N, S, W, E, cellDegree, bitNat]
  have h₂ (p : Fin 12 × Fin n) : gridIncoming board p.1.val p.2.val = W p + N p := by
    cases h : board p.1.val p.2.val <;> simp [h, W, N, gridIncoming, bitNat]
  simp only [h₁, h₂, Finset.sum_add_distrib]
  omega

theorem snakeBoard_sum_incoming {n : ℕ} {l : List (Fin 12 × Fin n)} (hl : IsSnake l)
    (hne : 0 < l.length) :
    (∑ p : Fin 12 × Fin n, gridIncoming (snakeBoard l) p.1.val p.2.val) = l.length-1 := by
  classical
  have hb := grid_degree_twice_incoming (snakeBoard l) n
    (snakeBoard_rowSupport l) (snakeBoard_columnSupport l)
  let f : Fin 12 × Fin n → ℕ := fun p =>
    cellDegree (snakeBoard l) p.1.val p.2.val
  have hs : (Finset.univ.filter fun p : Fin 12 × Fin n =>
      snakeBoard l p.1.val p.2.val = true) = l.toFinset := by
    ext p
    simp [snakeBoard_at_fin]
  change (∑ p : Fin 12 × Fin n, if snakeBoard l p.1.val p.2.val = true then f p else 0) = _ at hb
  rw [← Finset.sum_filter, hs] at hb
  have he : ∑ p ∈ l.toFinset, f p = ∑ i : Fin l.length, f (l.get i) := by
    symm
    refine Finset.sum_bij (fun i _ => l.get i) ?_ ?_ ?_ ?_
    · simp
    · intro i hi j hj h
      exact (List.nodup_iff_injective_get.mp hl.1) h
    · intro p hp
      obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hp)
      exact ⟨⟨i,hi⟩,Finset.mem_univ _,he⟩
    · intros
      rfl
  rw [he] at hb
  change (∑ i : Fin l.length, cellDegree (snakeBoard l) (l.get i).1.val (l.get i).2.val) = _ at hb
  rw [snakeBoard_sum_degree hl hne] at hb
  omega


/-- A finite occupied set, with order labels checked by its local grid edges. -/
structure RankedWitness {n : ℕ} (cells : Finset (Fin 12 × Fin n)) where
  rank : {p // p ∈ cells} → ℕ
  zero : ∃ p, rank p = 0
  uniqueZero : ∀ p q, rank p = 0 → rank q = 0 → p = q
  location : ∀ p q, Adj p.val q.val → rank p + 1 = rank q ∨ rank q + 1 = rank p
  predecessor : ∀ p, 0 < rank p → ∃ q, Adj q.val p.val ∧ rank q + 1 = rank p
  uniqueSuccessor : ∀ p q q', Adj p.val q.val → Adj p.val q'.val →
    rank p + 1 = rank q → rank p + 1 = rank q' → q = q'

theorem RankedWitness.injective {n : ℕ} {cells : Finset (Fin 12 × Fin n)}
    (w : RankedWitness cells) : Function.Injective w.rank := by
  have aux : ∀ k x y, w.rank x = k → w.rank y = k → x = y := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x y hx hy
      by_cases hk : k = 0
      · exact w.uniqueZero x y (hx.trans hk) (hy.trans hk)
      · obtain ⟨u, hau, hu⟩ := w.predecessor x (by omega)
        obtain ⟨v, hav, hv⟩ := w.predecessor y (by omega)
        have hlt : w.rank u < k := by omega
        have huv : u = v := ih (w.rank u) hlt u v rfl (by omega)
        subst v
        exact w.uniqueSuccessor u x y hau hav hu hv
  intro x y h
  exact aux _ x y h rfl

theorem RankedWitness.initialSegment {n : ℕ} {cells : Finset (Fin 12 × Fin n)}
    (w : RankedWitness cells) (p : {p // p ∈ cells}) {k : ℕ} (hk : k ≤ w.rank p) :
    ∃ q, w.rank q = k := by
  have aux : ∀ l (p : {p // p ∈ cells}), w.rank p = l → k ≤ l → ∃ q, w.rank q = k := by
    intro l
    induction l using Nat.strong_induction_on with
    | h l ih =>
      intro x hx hl
      by_cases he : l = k
      · exact ⟨x, hx.trans he⟩
      · obtain ⟨u, _, hu⟩ := w.predecessor x (by omega)
        exact ih (w.rank u) (by omega) u rfl (by omega)
  exact aux _ p rfl hk

theorem rankedWitness_adj_symm {n : ℕ} {p q : Fin 12 × Fin n} (h : Adj p q) : Adj q p := by
  unfold Adj at *
  tauto

theorem RankedWitness.toSnake {n : ℕ} {cells : Finset (Fin 12 × Fin n)}
    (w : RankedWitness cells) : ∃ l : List (Fin 12 × Fin n), IsSnake l ∧ l.length = cells.card := by
  classical
  let ranks := cells.attach.image w.rank
  have hn : ranks.Nonempty := by
    obtain ⟨p, hp⟩ := w.zero
    exact ⟨0, Finset.mem_image.mpr ⟨p, Finset.mem_attach _ _, hp⟩⟩
  let top := ranks.max' hn
  obtain ⟨pₘ, _, hpₘ⟩ := Finset.mem_image.mp (Finset.max'_mem ranks hn)
  let f : {p // p ∈ cells} → Fin (top+1) := fun p =>
    ⟨w.rank p, Nat.lt_succ_of_le (Finset.le_max' ranks _ (Finset.mem_image.mpr ⟨p, Finset.mem_attach _ _, rfl⟩))⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun p q h => w.injective (congrArg Fin.val h), ?_⟩
    intro j
    have hj : j.val ≤ w.rank pₘ := by
      have := j.isLt
      change w.rank pₘ = top at hpₘ
      omega
    obtain ⟨p, hp⟩ := w.initialSegment pₘ hj
    exact ⟨p, Fin.ext hp⟩
  let equiv := Equiv.ofBijective f hbij
  let l : List (Fin 12 × Fin n) := List.ofFn fun i => (equiv.symm i).val
  have hl : l.length = top + 1 := by simp [l]
  have hrank (j : Fin (top+1)) : w.rank (equiv.symm j) = j.val :=
    congrArg Fin.val (equiv.apply_symm_apply j)
  refine ⟨l, ⟨?_, ?_⟩, ?_⟩
  · rw [List.nodup_iff_injective_get]
    intro i j he
    have hi : i.val < top + 1 := by simpa [hl] using i.isLt
    have hj : j.val < top + 1 := by simpa [hl] using j.isLt
    have he' : (equiv.symm ⟨i.val, hi⟩).val = (equiv.symm ⟨j.val, hj⟩).val := by
      change l[i.val] = l[j.val] at he
      simpa only [l, List.getElem_ofFn] using he
    have he'' : (⟨i.val, hi⟩ : Fin (top+1)) = ⟨j.val, hj⟩ :=
      equiv.symm.injective (Subtype.ext he')
    exact Fin.ext (congrArg (fun z : Fin (top+1) => z.val) he'')
  · intro i j hi hj
    have hi' : i < top + 1 := hl ▸ hi
    have hj' : j < top + 1 := hl ▸ hj
    let x := equiv.symm ⟨i, hi'⟩
    let y := equiv.symm ⟨j, hj'⟩
    have hx : w.rank x = i := hrank ⟨i, hi'⟩
    have hy : w.rank y = j := hrank ⟨j, hj'⟩
    simp only [l, List.getElem_ofFn]
    change Adj x.val y.val ↔ _
    constructor
    · intro ha
      simpa only [hx, hy] using w.location x y ha
    · intro h
      rcases h with h | h
      · obtain ⟨u, hu, hu'⟩ := w.predecessor y (by omega)
        have he : u = x := w.injective (by omega)
        simpa [he] using hu
      · obtain ⟨u, hu, hu'⟩ := w.predecessor x (by omega)
        have he : u = y := w.injective (by omega)
        subst u
        exact rankedWitness_adj_symm hu
  · rw [hl]
    have hc := Fintype.card_congr equiv
    simpa using hc.symm


abbrev Digits := ℕ → Fin 4

def alignDigits (d : Fin 4) (ds : Digits) : Digits :=
  fun j => if j = 13 then d else ds (j+1)

def portSlack (d : Fin 4) : ℕ := if d.val ≤ 1 then 0 else if d.val = 2 then 1 else 2

def aboveInColumn (row : Fin 12) (above : Fin 4) : Fin 4 :=
  if row.val = 0 then 0 else above

def capSlot (d : Fin 4) : Fin 4 := Fin.ofNat 4 (min d.val 2)

structure LocalOutcome where
  current : Fin 4
  retainedAbove : Fin 4
  priorWest : Bool
  links : ℕ

def lagRule (row : Fin 12) (left above : Fin 4) (west bit : Bool) : Option LocalOutcome :=
  let up := aboveInColumn row above
  let keep := left != 0
  let captured := bitNat keep + bitNat (up != 0)
  if bit then
    if left == 1 || up == 1 || (keep && up != 0 && west) then none
    else
      let d := Fin.ofNat 4 (3 - captured)
      some ⟨if row.val = 11 then capSlot d else d,
        if row.val = 0 then above else capSlot (if up = 0 then 0 else Fin.ofNat 4 (up.val-1)),
        keep, captured⟩
  else some ⟨0, if row.val = 0 then above else capSlot above, keep, 0⟩

def nextDigits (old : Digits) (o : LocalOutcome) (j : ℕ) : Fin 4 :=
  if j = 0 then 0
  else if j = 1 then Fin.ofNat 4 (bitNat o.priorWest)
  else if j = 2 then o.current
  else alignDigits o.retainedAbove old j

def lagEdgeCost (row : Fin 12) (bit : Bool) (o : LocalOutcome) : ℤ :=
  6 * (o.links : ℤ) - 3 * (bitNat bit : ℤ) - (if row.val = 11 then 22 else 0)

def nextRow (row : Fin 12) : Fin 12 :=
  Fin.ofNat 12 (row.val + 1)

def makeSlot (occupied : Bool) (degree : ℕ) : Fin 4 :=
  if occupied then Fin.ofNat 4 (3 - degree) else 0

theorem makeSlot_occupied (b : Bool) {d : ℕ} (hd : d ≤ 2) : (makeSlot b d != 0) = b := by
  interval_cases d <;> cases b <;> decide

theorem makeSlot_slack (b : Bool) {d : ℕ} (hd : d ≤ 2) :
    portSlack (makeSlot b d) = if b then 2-d else 0 := by
  interval_cases d <;> cases b <;> decide

theorem makeSlot_not_closed (b : Bool) {d : ℕ} (hd : d ≤ 1) : makeSlot b d ≠ 1 := by
  interval_cases d <;> cases b <;> decide

def oldDegree (board : GridOccupancy) (r c : ℤ) : ℕ :=
  bitNat (board (r-1) c) + bitNat (board r (c-1)) + bitNat (board (r+1) c)

def partialDegree (board : GridOccupancy) (before : ℕ) (r c : ℤ) : ℕ :=
  bitNat (board (r-1) c) + bitNat (board r (c-1)) +
    (if r+1 < (before : ℤ) then bitNat (board (r+1) c) else 0)

def oldSlot (board : GridOccupancy) (r c : ℤ) : Fin 4 :=
  makeSlot (board r c) (oldDegree board r c)

def partialSlot (board : GridOccupancy) (before : ℕ) (r c : ℤ) : Fin 4 :=
  makeSlot (board r c) (partialDegree board before r c)

def sweepSlot (board : GridOccupancy) (front : Fin 12) (col : ℤ) (row : ℕ) : Fin 4 :=
  if row < front.val then
    let val := partialSlot board front.val (row : ℤ) col
    if row+1 = front.val then val else capSlot val
  else capSlot (oldSlot board (row : ℤ) (col-1))

def sweepWest (board : GridOccupancy) (front : Fin 12) (col : ℤ) : Bool :=
  if front.val = 0 then board 11 (col-2) else board ((front.val : ℤ)-1) (col-1)

def sweepDigits (board : GridOccupancy) (front : Fin 12) (col : ℤ) : Digits :=
  fun i => if i = 0 then 0
    else if i = 1 then Fin.ofNat 4 (bitNat (sweepWest board front col))
    else if i < 14 then sweepSlot board front col ((front.val + i + 9) % 12)
    else 0

theorem oldSlot_occupied (board : GridOccupancy) (h : degreeBound board) (r c : ℤ) :
    (oldSlot board r c != 0) = board r c := by
  by_cases hb : board r c = true
  · have hd := h r c hb
    unfold degreeBound at h
    unfold cellDegree at hd
    have hd' : oldDegree board r c ≤ 2 := by
      unfold oldDegree
      omega
    exact makeSlot_occupied _ hd'
  · have hb' : board r c = false := by simpa using hb
    simp [oldSlot, makeSlot, hb']

theorem cellDeficit_old (board : GridOccupancy) (h : degreeBound board) (r c : ℤ) :
    cellDeficit board r c =
      portSlack (oldSlot board r c) - (if board r c then bitNat (board r (c+1)) else 0) := by
  by_cases hb : board r c = true
  · have hd := h r c hb
    unfold cellDegree at hd
    have hd' : oldDegree board r c ≤ 2 := by
      unfold oldDegree
      omega
    simp only [cellDeficit, hb, ↓reduceIte, oldSlot, makeSlot_slack _ hd']
    unfold cellDegree oldDegree
    omega
  · have hb' : board r c = false := by simpa using hb
    simp [cellDeficit, oldSlot, makeSlot, portSlack, hb']

theorem sweep_support_0 (board : GridOccupancy) (n : ℕ) (hb : columnSupport board n) :
    sweepDigits board 0 0 = fun _ => 0 := by
  funext i
  unfold sweepDigits
  split
  · rfl
  split
  · simp [sweepWest, hb 11 (-2) (Or.inl (by omega)), bitNat]
  split
  · simp [sweepSlot, oldSlot, makeSlot, hb _ (-1) (Or.inl (by omega)), capSlot]
  · rfl

theorem sweep_left (board : GridOccupancy) (front : Fin 12) (col : ℤ) :
    sweepDigits board front col 3 = capSlot (oldSlot board (front.val : ℤ) (col-1)) := by
  have hm : (front.val + 3 + 9) % 12 = front.val := by
    have := front.isLt
    omega
  simp [sweepDigits, sweepSlot, hm]

theorem sweep_upper {board : GridOccupancy} {front : Fin 12} (col : ℤ) (h : front.val ≠ 0) :
    sweepDigits board front col 2 =
      partialSlot board front.val ((front.val : ℤ)-1) col := by
  have hm : (front.val + 2 + 9) % 12 = front.val-1 := by
    have := front.isLt
    omega
  have hs : front.val - 1 < front.val := by omega
  simp [sweepDigits, sweepSlot, hm, hs, show front.val - 1 + 1 = front.val by omega,
    Nat.cast_sub (by omega : 1 ≤ front.val)]


theorem capSlot_occupied (d : Fin 4) : (capSlot d != 0) = (d != 0) := by
  revert d
  decide +kernel

theorem capSlot_not_closed {d : Fin 4} (hd : d ≠ 1) : capSlot d ≠ 1 := by
  exact (by decide : ∀ q : Fin 4, q ≠ 1 → capSlot q ≠ 1) d hd

def incomingLinks (board : GridOccupancy) (row col : ℤ) : ℕ :=
  if board row col then bitNat (board row (col-1)) + bitNat (board (row-1) col) else 0

def gridOutcome (board : GridOccupancy) (front : Fin 12) (col : ℤ) : LocalOutcome :=
  let r : ℤ := front.val
  let current := makeSlot (board r col)
    (bitNat (board (r-1) col) + bitNat (board r (col-1)))
  ⟨if front.val = 11 then capSlot current else current,
    if front.val = 0 then sweepDigits board front col 2
    else capSlot (partialSlot board (front.val+1) (r-1) col),
    board r (col-1), incomingLinks board r col⟩

theorem partialDegree_upper (board : GridOccupancy) (r c : ℤ) (before : ℕ) :
    partialDegree board before r c ≤ cellDegree board r c := by
  unfold partialDegree cellDegree
  split <;> omega

theorem partialSlot_occupied (board : GridOccupancy) (h : degreeBound board)
    (before : ℕ) (r c : ℤ) :
    (partialSlot board before r c != 0) = board r c := by
  by_cases hb : board r c = true
  · exact makeSlot_occupied _ ((partialDegree_upper _ _ _ _).trans (h _ _ hb))
  · have hb' : board r c = false := by simpa using hb
    simp [partialSlot, makeSlot, hb']

theorem makeSlot_gains_neighbor (occupied : Bool) (x : ℕ) (hx : x ≤ 1) :
    (if makeSlot occupied x = 0 then 0 else Fin.ofNat 4 ((makeSlot occupied x).val-1)) =
      makeSlot occupied (x+1) := by
  interval_cases x <;> cases occupied <;> decide

theorem LocalOutcome.eq_of_fields {x y : LocalOutcome}
    (hc : x.current = y.current) (ha : x.retainedAbove = y.retainedAbove)
    (hw : x.priorWest = y.priorWest) (hl : x.links = y.links) : x = y := by
  cases x
  cases y
  congr

set_option maxRecDepth 4096 in
theorem sweep_rule_of_grid (board : GridOccupancy) (hd : degreeBound board)
    (hs : rowSupport board) (hq : noSquares board) (front : Fin 12) (col : ℤ) :
    lagRule front (sweepDigits board front col 3) (sweepDigits board front col 2)
      (sweepWest board front col) (board (front.val : ℤ) col) = some (gridOutcome board front col) := by
  let r : ℤ := front.val
  let left := board r (col-1)
  let north := board (r-1) col
  let fill := board r col
  let prev := sweepDigits board front col 3
  let up := aboveInColumn front (sweepDigits board front col 2)
  have hkeep : (prev != 0) = left := by
    simp [prev, sweep_left, capSlot_occupied, oldSlot_occupied board hd, left, r]
  have hupper : (up != 0) = north := by
    by_cases h : front.val = 0
    · have hn := hs (r-1) col (Or.inl (by dsimp [r]; omega))
      simp [up, aboveInColumn, h, north, hn]
    · simp [up, aboveInColumn, h, sweep_upper col h, partialSlot_occupied board hd, north, r]
  have hpart : partialDegree board front.val (r-1) col =
      bitNat (board (r-2) col) + bitNat (board (r-1) (col-1)) := by
    simp [partialDegree, r, show (front.val : ℤ) - 1 - 1 = (front.val : ℤ) - 2 by omega]
  have hpart' : partialDegree board (front.val+1) (r-1) col =
      partialDegree board front.val (r-1) col + bitNat fill := by
    rw [hpart]
    simp [partialDegree, r, fill, show (front.val : ℤ) - 1 - 1 = (front.val : ℤ) - 2 by omega,
      show (front.val : ℤ) - 1 + 1 = (front.val : ℤ) by omega]
  by_cases hfill : fill = true
  · have hprev : prev ≠ 1 := by
      rw [show prev = capSlot (oldSlot board r (col-1)) by exact sweep_left board _ _]
      apply capSlot_not_closed
      by_cases hl : left = true
      · have hp := hd r (col-1) hl
        simp only [cellDegree, show col - 1 + 1 = col by omega, show board r col = true from hfill,
          bitNat, ↓reduceIte] at hp
        apply makeSlot_not_closed
        unfold oldDegree
        change _ ≤ 1
        simp only [bitNat]
        omega
      · have hl' : left = false := by simpa using hl
        simp [oldSlot, makeSlot, show board r (col-1) = false from hl']
    have hdegree : north = true → partialDegree board front.val (r-1) col ≤ 1 := by
      intro hn
      have hh := hd (r-1) col hn
      rw [hpart]
      unfold cellDegree at hh
      rw [show r - 1 - 1 = r-2 by omega, show r - 1 + 1 = r by omega, show board r col = true from hfill] at hh
      simp only [bitNat, ↓reduceIte] at hh ⊢
      omega
    have hup : up ≠ 1 := by
      by_cases hz : front.val = 0
      · simp [up, aboveInColumn, hz]
      · simp only [up, aboveInColumn, hz, ↓reduceIte, sweep_upper col hz]
        by_cases hn : north = true
        · exact makeSlot_not_closed _ (hdegree hn)
        · have hf : north = false := by simpa using hn
          simp [partialSlot, makeSlot, show board ((front.val : ℤ)-1) col = false from hf]
    have hcorner : (left && north && sweepWest board front col) = false := by
      by_cases hr : front.val = 0
      · have hh := hs (r-1) col (Or.inl (by dsimp [r]; omega))
        simp [north, hh]
      · have hz := hq (r-1) (col-1)
        rw [show r-1+1=r by omega, show col-1+1=col by omega,
          show board r col = true from hfill] at hz
        simpa [sweepWest, hr, left, north, r, Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using hz
    have hretain :
        (if front.val = 0 then sweepDigits board front col 2
        else capSlot (if up = 0 then 0 else Fin.ofNat 4 (up.val-1))) =
        (gridOutcome board front col).retainedAbove := by
      change (if front.val = 0 then sweepDigits board front col 2
        else capSlot (if up = 0 then 0 else Fin.ofNat 4 (up.val-1))) =
        (if front.val = 0 then sweepDigits board front col 2
        else capSlot (partialSlot board (front.val+1) (r-1) col))
      by_cases hn : front.val = 0
      · simp [hn]
      · rw [if_neg hn, if_neg hn]
        congr 1
        change (if up = 0 then 0 else Fin.ofNat 4 (up.val-1)) = partialSlot board (front.val+1) (r-1) col
        have hups : up = partialSlot board front.val (r-1) col := by simp [up, aboveInColumn, hn, sweep_upper col hn, r]
        rw [hups, partialSlot, partialSlot, hpart', show bitNat fill = 1 by simp [hfill,bitNat]]
        by_cases hn' : north = true
        · exact makeSlot_gains_neighbor _ _ (hdegree hn')
        · have hz : north = false := by simpa using hn'
          simp [makeSlot, show board (r-1) col = false from hz]
    unfold lagRule
    change (if fill then
      if prev == 1 || up == 1 || ((prev != 0) && up != 0 && sweepWest board front col)
      then none else _ else _) = _
    have hp : (prev == 1) = false := by simpa using hprev
    have hu : (up == 1) = false := by simpa using hup
    have hc : ((prev != 0) && up != 0 && sweepWest board front col) = false := by rw [hkeep,hupper,hcorner]
    simp only [hfill, hp, hu, hc, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    apply LocalOutcome.eq_of_fields
    · change (if front.val = 11 then capSlot (Fin.ofNat 4 (3 - (bitNat (prev != 0) + bitNat (up != 0))))
        else Fin.ofNat 4 (3 - (bitNat (prev != 0) + bitNat (up != 0)))) = (gridOutcome board front col).current
      rw [hkeep, hupper]
      simp only [gridOutcome, makeSlot, r, left, north, show board (front.val : ℤ) col = true from hfill, ↓reduceIte]
      rw [Nat.add_comm]
    · change (if (front : ℕ) = 0 then sweepDigits board front col 2
        else capSlot (if up = 0 then 0 else Fin.ofNat 4 (up.val-1))) = (gridOutcome board front col).retainedAbove
      exact hretain
    · exact hkeep
    · change bitNat (prev != 0) + bitNat (up != 0) = incomingLinks board r col
      rw [hkeep, hupper]
      simp [incomingLinks, show board r col = true from hfill, r, left, north]
  · have hf : fill = false := by simpa using hfill
    unfold lagRule
    simp only [show board (front.val : ℤ) col = false from hf, Bool.false_eq_true,
      ↓reduceIte, Option.some.injEq]
    apply LocalOutcome.eq_of_fields
    · simp [gridOutcome, makeSlot, show board (front.val : ℤ) col = false from hf, capSlot]
    · change (if front.val = 0 then sweepDigits board front col 2 else capSlot (sweepDigits board front col 2)) =
          (if front.val = 0 then sweepDigits board front col 2
          else capSlot (partialSlot board (front.val+1) (r-1) col))
      by_cases hz : front.val = 0
      · simp [hz]
      · rw [if_neg hz, if_neg hz, sweep_upper col hz, partialSlot, partialSlot, hpart',
          show bitNat fill = 0 by simp [hf, bitNat], add_zero]
    · exact hkeep
    · simp [gridOutcome, incomingLinks, show board (front.val : ℤ) col = false from hf]

def nextColumn (front : Fin 12) (col : ℤ) : ℤ :=
  if front.val = 11 then col + 1 else col

theorem capSlot_idempotent (d : Fin 4) : capSlot (capSlot d) = capSlot d := by
  revert d
  decide +kernel

theorem nextRow_val (front : Fin 12) :
    (nextRow front).val = if front.val = 11 then 0 else front.val + 1 := by
  unfold nextRow
  simp only [Fin.val_ofNat]
  split <;> omega

theorem partialSlot_of_south_done (board : GridOccupancy) {before row : ℕ} (col : ℤ)
    (h : row+1 < before) :
    partialSlot board before row col = oldSlot board row col := by
  simp [partialSlot, partialDegree, oldSlot, oldDegree, show (row : ℤ)+1 < before by omega]

theorem partialSlot_of_south_pending (board : GridOccupancy) {before row : ℕ} (col : ℤ)
    (h : before ≤ row+1) :
    partialSlot board before row col =
      makeSlot (board row col) (bitNat (board ((row : ℤ)-1) col) + bitNat (board row (col-1))) := by
  simp [partialSlot, partialDegree, show ¬(row : ℤ) + 1 < before by omega]

theorem gridNextDigits (board : GridOccupancy) (hs : rowSupport board)
    (front : Fin 12) (col : ℤ) :
    nextDigits (sweepDigits board front col) (gridOutcome board front col) =
      sweepDigits board (nextRow front) (nextColumn front col) := by
  funext j
  have hf : front.val < 12 := front.isLt
  have hnext := nextRow_val front
  have hcol : col + 1 - 1 = col := by omega
  have hcol' : col + 1 - 2 = col - 1 := by omega
  by_cases hlast : front.val = 11
  · rw [if_pos hlast] at hnext
    by_cases hlarge : 14 ≤ j
    · simp [nextDigits, alignDigits, sweepDigits, show j ≠ 0 by omega, show j ≠ 1 by omega,
        show j ≠ 2 by omega, show j ≠ 13 by omega, show ¬ j+1 < 14 by omega, show ¬ j < 14 by omega]
    by_cases hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 13
    · rcases hj with rfl | rfl | rfl | rfl
      · simp [nextDigits, sweepDigits]
      · simp [nextDigits, sweepDigits, gridOutcome, sweepWest, hnext, hlast, nextColumn, hcol']
      · have hbelow := hs 12 col (Or.inr (by decide))
        simp [nextDigits, sweepDigits, gridOutcome, hnext, hlast, nextColumn, hcol,
          sweepSlot, oldSlot, makeSlot, oldDegree, hbelow, bitNat]
      · norm_num [nextDigits, alignDigits, sweepDigits, gridOutcome, hnext, hlast,
          nextColumn, hcol, sweepSlot, oldSlot, oldDegree, partialSlot, partialDegree]
    · have hmid : 3 ≤ j ∧ j ≤ 12 := by omega
      have hphys : (11 + (j+1) + 9) % 12 = (0+j+9) % 12 := by omega
      have hrow : (0+j+9) % 12 + 1 < 11 := by omega
      simp only [nextDigits, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
        alignDigits, show j ≠ 13 by omega, ↓reduceIte, sweepDigits,
        show j+1 ≠ 0 by omega, show j+1 ≠ 1 by omega, show j+1 < 14 by omega,
        show j < 14 by omega, hlast, hnext, nextColumn, hcol, if_pos, hphys,
        sweepSlot]
      have hh : (0+j+9)%12 < 11 := by omega
      rw [if_pos hh, if_neg (show ¬ (0+j+9)%12 < 0 by omega),
        if_neg (show (0+j+9)%12+1 ≠ 11 by omega), partialSlot_of_south_done board col hrow]
  · rw [if_neg hlast] at hnext
    by_cases hlarge : 14 ≤ j
    · simp [nextDigits, alignDigits, sweepDigits, show j ≠ 0 by omega, show j ≠ 1 by omega,
        show j ≠ 2 by omega, show j ≠ 13 by omega, show ¬j+1 < 14 by omega, show ¬j < 14 by omega]
    by_cases hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 13
    · rcases hj with rfl | rfl | rfl | rfl
      · simp [nextDigits, sweepDigits]
      · simp [nextDigits, sweepDigits, gridOutcome, sweepWest, hnext, hlast, nextColumn]
      · have hp : (front.val + 1 + 2 + 9) % 12 = front.val := by omega
        simp only [nextDigits, OfNat.ofNat_ne_zero, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
          sweepDigits, hnext, hlast, nextColumn, hp, sweepSlot, Nat.lt_succ_self,
          gridOutcome, if_pos]
        simp [partialSlot_of_south_pending board col (Nat.le_refl _), Nat.add_comm]
      · have hp : (front.val + 1 + 13 + 9) % 12 = (front.val+11)%12 := by omega
        by_cases hz : front.val = 0
        · simp [nextDigits, alignDigits, sweepDigits, gridOutcome, hnext, hlast,
            nextColumn, hz, hp, sweepSlot]
        · have hx : (front.val+11)%12 = front.val-1 := by omega
          simp [nextDigits, alignDigits, sweepDigits, gridOutcome, hnext, hlast, nextColumn,
            hp, hz, hx, sweepSlot, show front.val-1 < front.val+1 by omega,
            show front.val-1 ≠ front.val by omega,
            Nat.cast_sub (by omega : 1 ≤ front.val)]
    · have hm : 3 ≤ j ∧ j ≤ 12 := by omega
      let p := (front.val+(j+1)+9)%12
      have hp : (front.val+1+j+9)%12=p := by dsimp [p]; omega
      have hn : p ≠ front.val ∧ p+1 ≠ front.val := by dsimp [p]; omega
      simp only [nextDigits, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
        alignDigits, show j ≠ 13 by omega, ↓reduceIte, sweepDigits,
        show j+1 ≠ 0 by omega, show j+1 ≠ 1 by omega, show j+1 < 14 by omega,
        show j < 14 by omega, hnext, nextColumn, hlast, hp, not_false_eq_true,
        sweepSlot]
      change (if p < front.val then
          if p+1 = front.val then partialSlot board front.val p col else capSlot (partialSlot board front.val p col)
        else capSlot (oldSlot board p (col-1))) =
        (if p < front.val+1 then
          if p+1 = front.val+1 then partialSlot board (front.val+1) p col else capSlot (partialSlot board (front.val+1) p col)
        else capSlot (oldSlot board p (col-1)))
      by_cases hsmall : p < front.val
      · rw [if_pos hsmall, if_pos (by omega : p < front.val+1), if_neg hn.2,
          if_neg (show p+1 ≠ front.val+1 by omega),
          partialSlot_of_south_done board col (by omega : p+1 < front.val),
          partialSlot_of_south_done board col (by omega : p+1 < front.val+1)]
      · rw [if_neg hsmall, if_neg (by omega : ¬ p < front.val+1)]


def scanRow (i : ℕ) : Fin 12 := Fin.ofNat 12 i
def scanColumn (i : ℕ) : ℤ := (i/12 : ℕ)

theorem scanRow_next (i : ℕ) : scanRow (i+1) = nextRow (scanRow i) := by
  apply Fin.ext
  simp only [scanRow, nextRow, Fin.val_ofNat]
  omega

theorem scanColumn_next (i : ℕ) : scanColumn (i+1) = nextColumn (scanRow i) (scanColumn i) := by
  simp only [scanColumn, nextColumn, scanRow, Fin.val_ofNat]
  by_cases h : i % 12 = 11 <;> simp [h] <;> omega

def scanReward (board : GridOccupancy) (i : ℕ) : ℤ :=
  lagEdgeCost (scanRow i) (board (scanRow i).val (scanColumn i))
    (gridOutcome board (scanRow i) (scanColumn i))

def scanWeight (board : GridOccupancy) : ℕ → ℤ
  | 0 => 0
  | i+1 => scanWeight board i + scanReward board i

theorem capped_port_val (d : Fin 4) : (capSlot d).val ≤ 2 := by
  exact (by decide : ∀ d : Fin 4, (capSlot d).val ≤ 2) d

theorem left_port_capped (board : GridOccupancy) (r : Fin 12) (c : ℤ) :
    (sweepDigits board r c 3).val ≤ 2 := by
  rw [sweep_left]
  exact capped_port_val _

theorem first_row_above_capped (board : GridOccupancy) (r : Fin 12) (c : ℤ) (h : r.val = 0) :
    (sweepDigits board r c 2).val ≤ 2 := by
  have hr : r = 0 := Fin.ext h
  subst r
  simp only [sweepDigits, OfNat.ofNat_ne_zero, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
  change (capSlot (oldSlot board 11 (c-1))).val ≤ 2
  exact capped_port_val _

theorem sum_last_row :
    (∑ r : Fin 12, if r.val = 11 then (22 : ℤ) else 0) = 22 := by
  decide +kernel


def witness_17 : List (Fin 12 × Fin 17) :=
  [(5,16), (4,16), (4,15), (3,15), (2,15), (2,16), (1,16), (0,16),
  (0,15), (0,14), (1,14), (1,13), (1,12), (0,12), (0,11), (0,10),
  (1,10), (2,10), (2,11), (3,11), (3,12), (3,13), (4,13), (5,13),
  (5,14), (6,14), (6,15), (7,15), (7,16), (8,16), (9,16), (10,16),
  (11,16), (11,15), (11,14), (10,14), (9,14), (8,14), (8,13), (7,13),
  (7,12), (6,12), (6,11), (5,11), (5,10), (4,10), (4,9), (3,9),
  (3,8), (2,8), (2,7), (1,7), (1,6), (0,6), (0,5), (0,4),
  (1,4), (2,4), (2,5), (3,5), (3,6), (4,6), (4,7), (5,7),
  (5,8), (6,8), (6,9), (7,9), (7,10), (8,10), (8,11), (9,11),
  (9,12), (10,12), (11,12), (11,11), (11,10), (11,9), (11,8), (10,8),
  (9,8), (8,8), (8,7), (7,7), (7,6), (6,6), (6,5), (5,5),
  (5,4), (4,4), (4,3), (3,3), (3,2), (2,2), (1,2), (0,2),
  (0,1), (0,0), (1,0), (2,0), (3,0), (4,0), (4,1), (5,1),
  (5,2), (6,2), (6,3), (7,3), (7,4), (8,4), (8,5), (9,5),
  (9,6), (10,6), (11,6), (11,5), (11,4), (10,4), (10,3), (10,2),
  (11,2), (11,1), (11,0), (10,0), (9,0), (9,1), (8,1), (7,1),
  (7,0), (6,0)]

def rank_17 : Fin 12 × Fin 17 → ℕ := rankAt 317058443869728648214776881378483443966616871225921672165123180746384812358233341524004270209998484760202867004910500262191313564320395502791897095028533242674391298661439499419516715213789289041156277722391279820285610967332900948405948584826741236680599032411320210883212431872386017513521293260805201350214952094614353552006337164421478135633743736304486106026204853783411879113542846617374067488068381280892958001029220710281641598611162413754248461400523525935283481174239875660954651401825147713777016839354297167656194944839152031454243052373602

structure Verify_17 where
  indexed : ∀ i : Fin witness_17.length, rank_17 (witness_17.get i) = i.val+1
  chain : witness_17.IsChain Adj
  localGrid : rankGridSafe rank_17

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def verified_17 : Verify_17 := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem lower_17 : 130 ≤ a 17 :=
  le_a_of_snake (isSnake_of_rank verified_17.indexed verified_17.chain verified_17.localGrid)

def witness_20 : List (Fin 12 × Fin 20) :=
  [(5,19), (4,19), (4,18), (3,18), (2,18), (2,19), (1,19), (0,19),
  (0,18), (0,17), (1,17), (1,16), (1,15), (0,15), (0,14), (0,13),
  (1,13), (2,13), (2,14), (3,14), (3,15), (3,16), (4,16), (5,16),
  (5,17), (6,17), (6,18), (7,18), (7,19), (8,19), (9,19), (10,19),
  (11,19), (11,18), (11,17), (10,17), (9,17), (8,17), (8,16), (7,16),
  (7,15), (6,15), (6,14), (5,14), (5,13), (4,13), (4,12), (3,12),
  (3,11), (2,11), (2,10), (1,10), (1,9), (0,9), (0,8), (0,7),
  (1,7), (2,7), (2,8), (3,8), (3,9), (4,9), (4,10), (5,10),
  (5,11), (6,11), (6,12), (7,12), (7,13), (8,13), (8,14), (9,14),
  (9,15), (10,15), (11,15), (11,14), (11,13), (11,12), (11,11), (10,11),
  (9,11), (8,11), (8,10), (7,10), (7,9), (6,9), (6,8), (5,8),
  (5,7), (4,7), (4,6), (3,6), (3,5), (2,5), (2,4), (1,4),
  (1,3), (1,2), (0,2), (0,1), (0,0), (1,0), (2,0), (2,1),
  (3,1), (3,2), (3,3), (4,3), (4,4), (5,4), (5,5), (6,5),
  (6,6), (7,6), (7,7), (8,7), (8,8), (9,8), (9,9), (10,9),
  (11,9), (11,8), (11,7), (10,7), (10,6), (9,6), (9,5), (8,5),
  (8,4), (8,3), (7,3), (6,3), (6,2), (5,2), (5,1), (5,0),
  (6,0), (7,0), (7,1), (8,1), (9,1), (9,0), (10,0), (11,0),
  (11,1), (11,2), (10,2), (10,3), (10,4), (11,4), (11,5)]

def rank_20 : Fin 12 × Fin 20 → ℕ := rankAt 10835723611759967027567175811844420443238983682305393780019176899172513369931325758791483055193912283103324688980618517279394321359858768266615973762862204615066630629373903197715757689953756145003547737965041908324921886421045227383107105971521591963849845365115070906518657882713896746276985475855367834054814444515197276312626028199570813413335159170695237764735332031547632089260275087340725057225875281934511863228015377297382505037905922894623317499694828757812126650915807434259736947882562562260418901298193385488215731762767002316659720874924558993921418721646248202882589625238226123109335085835598659795068732185876402759742518711614753893

structure Verify_20 where
  indexed : ∀ i : Fin witness_20.length, rank_20 (witness_20.get i) = i.val+1
  chain : witness_20.IsChain Adj
  localGrid : rankGridSafe rank_20

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def verified_20 : Verify_20 := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem lower_20 : 151 ≤ a 20 :=
  le_a_of_snake (isSnake_of_rank verified_20.indexed verified_20.chain verified_20.localGrid)

def witness_21 : List (Fin 12 × Fin 21) :=
  [(5,20), (4,20), (4,19), (3,19), (2,19), (2,20), (1,20), (0,20),
  (0,19), (0,18), (1,18), (1,17), (1,16), (0,16), (0,15), (0,14),
  (1,14), (2,14), (2,15), (3,15), (3,16), (3,17), (4,17), (5,17),
  (5,18), (6,18), (6,19), (7,19), (7,20), (8,20), (9,20), (10,20),
  (11,20), (11,19), (11,18), (10,18), (9,18), (8,18), (8,17), (7,17),
  (7,16), (6,16), (6,15), (5,15), (5,14), (4,14), (4,13), (3,13),
  (3,12), (2,12), (2,11), (1,11), (1,10), (0,10), (0,9), (0,8),
  (1,8), (2,8), (2,9), (3,9), (3,10), (4,10), (4,11), (5,11),
  (5,12), (6,12), (6,13), (7,13), (7,14), (8,14), (8,15), (9,15),
  (9,16), (10,16), (11,16), (11,15), (11,14), (11,13), (11,12), (10,12),
  (9,12), (8,12), (8,11), (7,11), (7,10), (6,10), (6,9), (5,9),
  (5,8), (4,8), (4,7), (3,7), (3,6), (2,6), (2,5), (1,5),
  (1,4), (0,4), (0,3), (0,2), (0,1), (0,0), (1,0), (2,0),
  (2,1), (2,2), (2,3), (3,3), (3,4), (4,4), (4,5), (5,5),
  (5,6), (6,6), (6,7), (7,7), (7,8), (8,8), (8,9), (9,9),
  (9,10), (10,10), (11,10), (11,9), (11,8), (10,8), (10,7), (9,7),
  (9,6), (8,6), (8,5), (8,4), (7,4), (6,4), (6,3), (5,3),
  (5,2), (4,2), (4,1), (4,0), (5,0), (6,0), (6,1), (7,1),
  (7,2), (8,2), (9,2), (9,1), (9,0), (10,0), (11,0), (11,1),
  (11,2), (11,3), (10,3), (10,4), (10,5), (11,5), (11,6)]

def rank_21 : Fin 12 × Fin 21 → ℕ := rankAt 3516393354330808313131883376435470616481738642463766593258684874707642197243408734100366441397850072319186173113322092271127598473152917142255199644533293251386645991064952790287906164325730015645818086599375070120503784010427933165608442541764616823324006059481315293632599146316511716609312956654466534173627445011279896787080815930408328432453346878125716603208001848124211996873548246899012767021056867742876363710738368158228518479057560710900365914983436205922501061992792762502200900627521739854628025451810824852318468305620148170633186216096995815712354237651340312460802634100537525290053014834745904187658816349216143730136454848846155494231070400035833961693137260826214

structure Verify_21 where
  indexed : ∀ i : Fin witness_21.length, rank_21 (witness_21.get i) = i.val+1
  chain : witness_21.IsChain Adj
  localGrid : rankGridSafe rank_21

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def verified_21 : Verify_21 := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem lower_21 : 159 ≤ a 21 :=
  le_a_of_snake (isSnake_of_rank verified_21.indexed verified_21.chain verified_21.localGrid)

def witness_23 : List (Fin 12 × Fin 23) :=
  [(5,22), (4,22), (4,21), (3,21), (2,21), (2,22), (1,22), (0,22),
  (0,21), (0,20), (1,20), (1,19), (1,18), (0,18), (0,17), (0,16),
  (1,16), (2,16), (2,17), (3,17), (3,18), (3,19), (4,19), (5,19),
  (5,20), (6,20), (6,21), (7,21), (7,22), (8,22), (9,22), (10,22),
  (11,22), (11,21), (11,20), (10,20), (9,20), (8,20), (8,19), (7,19),
  (7,18), (6,18), (6,17), (5,17), (5,16), (4,16), (4,15), (3,15),
  (3,14), (2,14), (2,13), (1,13), (1,12), (0,12), (0,11), (0,10),
  (1,10), (2,10), (2,11), (3,11), (3,12), (4,12), (4,13), (5,13),
  (5,14), (6,14), (6,15), (7,15), (7,16), (8,16), (8,17), (9,17),
  (9,18), (10,18), (11,18), (11,17), (11,16), (11,15), (11,14), (10,14),
  (9,14), (8,14), (8,13), (7,13), (7,12), (6,12), (6,11), (5,11),
  (5,10), (4,10), (4,9), (3,9), (3,8), (2,8), (2,7), (1,7),
  (1,6), (0,6), (0,5), (0,4), (1,4), (2,4), (2,5), (3,5),
  (3,6), (4,6), (4,7), (5,7), (5,8), (6,8), (6,9), (7,9),
  (7,10), (8,10), (8,11), (9,11), (9,12), (10,12), (11,12), (11,11),
  (11,10), (11,9), (11,8), (10,8), (9,8), (8,8), (8,7), (7,7),
  (7,6), (6,6), (6,5), (5,5), (5,4), (4,4), (4,3), (3,3),
  (3,2), (2,2), (1,2), (0,2), (0,1), (0,0), (1,0), (2,0),
  (3,0), (4,0), (4,1), (5,1), (5,2), (6,2), (6,3), (7,3),
  (7,4), (8,4), (8,5), (9,5), (9,6), (10,6), (11,6), (11,5),
  (11,4), (10,4), (10,3), (10,2), (11,2), (11,1), (11,0), (10,0),
  (9,0), (9,1), (8,1), (7,1), (7,0), (6,0)]

def rank_23 : Fin 12 × Fin 23 → ℕ := rankAt 370319442552662243632424456864617429289586823460993489371791089658347219488353959654551976856331078963003112199462146333700172976183401079912777207414181927469765847196404294449342598215611062503176610265359555521349150633551421126349360248008587894154484152393020553827396022047525859621899386766319974342073768673125081453051923830623629707249452760426186109170896826364405578489098588364441583804926996592369951554334026985861033679599908577109893252860725437752013493562941231471820470894197560965990448342816223228223671893822061575618393462108759319202262045207701035133542522650973414328973387051391808611481310380698195102153649647351746192205937861788965109136470952319620107179265233883826497179696293096317393135267991216057741654171278

structure Verify_23 where
  indexed : ∀ i : Fin witness_23.length, rank_23 (witness_23.get i) = i.val+1
  chain : witness_23.IsChain Adj
  localGrid : rankGridSafe rank_23

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def verified_23 : Verify_23 := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem lower_23 : 174 ≤ a 23 :=
  le_a_of_snake (isSnake_of_rank verified_23.indexed verified_23.chain verified_23.localGrid)

def witness_26 : List (Fin 12 × Fin 26) :=
  [(5,25), (4,25), (4,24), (3,24), (2,24), (2,25), (1,25), (0,25),
  (0,24), (0,23), (1,23), (1,22), (1,21), (0,21), (0,20), (0,19),
  (1,19), (2,19), (2,20), (3,20), (3,21), (3,22), (4,22), (5,22),
  (5,23), (6,23), (6,24), (7,24), (7,25), (8,25), (9,25), (10,25),
  (11,25), (11,24), (11,23), (10,23), (9,23), (8,23), (8,22), (7,22),
  (7,21), (6,21), (6,20), (5,20), (5,19), (4,19), (4,18), (3,18),
  (3,17), (2,17), (2,16), (1,16), (1,15), (0,15), (0,14), (0,13),
  (1,13), (2,13), (2,14), (3,14), (3,15), (4,15), (4,16), (5,16),
  (5,17), (6,17), (6,18), (7,18), (7,19), (8,19), (8,20), (9,20),
  (9,21), (10,21), (11,21), (11,20), (11,19), (11,18), (11,17), (10,17),
  (9,17), (8,17), (8,16), (7,16), (7,15), (6,15), (6,14), (5,14),
  (5,13), (4,13), (4,12), (3,12), (3,11), (2,11), (2,10), (1,10),
  (1,9), (0,9), (0,8), (0,7), (1,7), (2,7), (2,8), (3,8),
  (3,9), (4,9), (4,10), (5,10), (5,11), (6,11), (6,12), (7,12),
  (7,13), (8,13), (8,14), (9,14), (9,15), (10,15), (11,15), (11,14),
  (11,13), (11,12), (11,11), (10,11), (9,11), (8,11), (8,10), (7,10),
  (7,9), (6,9), (6,8), (5,8), (5,7), (4,7), (4,6), (3,6),
  (3,5), (2,5), (2,4), (1,4), (1,3), (1,2), (0,2), (0,1),
  (0,0), (1,0), (2,0), (2,1), (3,1), (3,2), (3,3), (4,3),
  (4,4), (5,4), (5,5), (6,5), (6,6), (7,6), (7,7), (8,7),
  (8,8), (9,8), (9,9), (10,9), (11,9), (11,8), (11,7), (10,7),
  (10,6), (9,6), (9,5), (8,5), (8,4), (8,3), (7,3), (6,3),
  (6,2), (5,2), (5,1), (5,0), (6,0), (7,0), (7,1), (8,1),
  (9,1), (9,0), (10,0), (11,0), (11,1), (11,2), (10,2), (10,3),
  (10,4), (11,4), (11,5)]

def rank_26 : Fin 12 × Fin 26 → ℕ := rankAt 12655960455071116247784330233703834280197657655535166891947568257366863823234524718344830659020901586914398740179252230185001842694619787037158965092844964396561214055225999786166981105129752145233205841070630778610085497019994971197944085753321328785768359597184447819882850144996197852766993611522897055752738462784837566697069506604543641478771133351515325804545277883903725811538394703600165212059431259253373902182651751257361183673155875185627947824600267471031108030276438337367740731264980131391980232018534869255320529081888658470215857877528018307241463553340121553800365893922692861709112240241804090969345930736920553088713589931513381347353919761092109834696807553738662098889361247570394060461671859300914035951994821212498515983993806981109780245798662780927793409035366594969518503916940881988028633335244338375122951601761625233

structure Verify_26 where
  indexed : ∀ i : Fin witness_26.length, rank_26 (witness_26.get i) = i.val+1
  chain : witness_26.IsChain Adj
  localGrid : rankGridSafe rank_26

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def verified_26 : Verify_26 := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem lower_26 : 195 ≤ a 26 :=
  le_a_of_snake (isSnake_of_rank verified_26.indexed verified_26.chain verified_26.localGrid)

def witness_27 : List (Fin 12 × Fin 27) :=
  [(5,26), (4,26), (4,25), (3,25), (2,25), (2,26), (1,26), (0,26),
  (0,25), (0,24), (1,24), (1,23), (1,22), (0,22), (0,21), (0,20),
  (1,20), (2,20), (2,21), (3,21), (3,22), (3,23), (4,23), (5,23),
  (5,24), (6,24), (6,25), (7,25), (7,26), (8,26), (9,26), (10,26),
  (11,26), (11,25), (11,24), (10,24), (9,24), (8,24), (8,23), (7,23),
  (7,22), (6,22), (6,21), (5,21), (5,20), (4,20), (4,19), (3,19),
  (3,18), (2,18), (2,17), (1,17), (1,16), (0,16), (0,15), (0,14),
  (1,14), (2,14), (2,15), (3,15), (3,16), (4,16), (4,17), (5,17),
  (5,18), (6,18), (6,19), (7,19), (7,20), (8,20), (8,21), (9,21),
  (9,22), (10,22), (11,22), (11,21), (11,20), (11,19), (11,18), (10,18),
  (9,18), (8,18), (8,17), (7,17), (7,16), (6,16), (6,15), (5,15),
  (5,14), (4,14), (4,13), (3,13), (3,12), (2,12), (2,11), (1,11),
  (1,10), (0,10), (0,9), (0,8), (1,8), (2,8), (2,9), (3,9),
  (3,10), (4,10), (4,11), (5,11), (5,12), (6,12), (6,13), (7,13),
  (7,14), (8,14), (8,15), (9,15), (9,16), (10,16), (11,16), (11,15),
  (11,14), (11,13), (11,12), (10,12), (9,12), (8,12), (8,11), (7,11),
  (7,10), (6,10), (6,9), (5,9), (5,8), (4,8), (4,7), (3,7),
  (3,6), (2,6), (2,5), (1,5), (1,4), (0,4), (0,3), (0,2),
  (0,1), (0,0), (1,0), (2,0), (2,1), (2,2), (2,3), (3,3),
  (3,4), (4,4), (4,5), (5,5), (5,6), (6,6), (6,7), (7,7),
  (7,8), (8,8), (8,9), (9,9), (9,10), (10,10), (11,10), (11,9),
  (11,8), (10,8), (10,7), (9,7), (9,6), (8,6), (8,5), (8,4),
  (7,4), (6,4), (6,3), (5,3), (5,2), (4,2), (4,1), (4,0),
  (5,0), (6,0), (6,1), (7,1), (7,2), (8,2), (9,2), (9,1),
  (9,0), (10,0), (11,0), (11,1), (11,2), (11,3), (10,3), (10,4),
  (10,5), (11,5), (11,6)]

def rank_27 : Fin 12 × Fin 27 → ℕ := rankAt 4107093982037922773555297098273718806611541923797126880163587027079093052505206006864054486364891753916811854055551018980722682263241795352397588751474305920038586502656038749947906243061306661437868027758823436856969965551418009121164636370536925109368145691797276997416938739564816230752374596323313242059249688194489756725038751481230115477607492286753467498091453460630144074229922162624215375168166670405714037693270863789902525040077567061000412891056090852113617795698124528924568813371035336680038365094286779691334232907379798679443145273941198190125301900442965786200243387972183561508209605751524276510898793217224344707074226954955808670594750536409616068572131238743504735364638650293729082670069731957168140441955256024858687764859445725241898325666583939744241367801213719764181869965762698628711029398650960202398983591595465306281328777184017248309783515178642

structure Verify_27 where
  indexed : ∀ i : Fin witness_27.length, rank_27 (witness_27.get i) = i.val+1
  chain : witness_27.IsChain Adj
  localGrid : rankGridSafe rank_27

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def verified_27 : Verify_27 := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem lower_27 : 203 ≤ a 27 :=
  le_a_of_snake (isSnake_of_rank verified_27.indexed verified_27.chain verified_27.localGrid)

def witness_30 : List (Fin 12 × Fin 30) :=
  [(5,29), (4,29), (4,28), (3,28), (2,28), (2,29), (1,29), (0,29),
  (0,28), (0,27), (1,27), (1,26), (1,25), (0,25), (0,24), (0,23),
  (1,23), (2,23), (2,24), (3,24), (3,25), (3,26), (4,26), (5,26),
  (5,27), (6,27), (6,28), (7,28), (7,29), (8,29), (9,29), (10,29),
  (11,29), (11,28), (11,27), (10,27), (9,27), (8,27), (8,26), (7,26),
  (7,25), (6,25), (6,24), (5,24), (5,23), (4,23), (4,22), (3,22),
  (3,21), (2,21), (2,20), (1,20), (1,19), (0,19), (0,18), (0,17),
  (1,17), (2,17), (2,18), (3,18), (3,19), (4,19), (4,20), (5,20),
  (5,21), (6,21), (6,22), (7,22), (7,23), (8,23), (8,24), (9,24),
  (9,25), (10,25), (11,25), (11,24), (11,23), (11,22), (11,21), (10,21),
  (9,21), (8,21), (8,20), (7,20), (7,19), (6,19), (6,18), (5,18),
  (5,17), (4,17), (4,16), (3,16), (3,15), (2,15), (2,14), (1,14),
  (1,13), (0,13), (0,12), (0,11), (1,11), (2,11), (2,12), (3,12),
  (3,13), (4,13), (4,14), (5,14), (5,15), (6,15), (6,16), (7,16),
  (7,17), (8,17), (8,18), (9,18), (9,19), (10,19), (11,19), (11,18),
  (11,17), (11,16), (10,16), (9,16), (9,15), (8,15), (8,14), (7,14),
  (7,13), (6,13), (6,12), (5,12), (5,11), (4,11), (4,10), (3,10),
  (3,9), (2,9), (1,9), (0,9), (0,8), (0,7), (1,7), (1,6),
  (1,5), (0,5), (0,4), (0,3), (0,2), (0,1), (1,1), (1,0),
  (2,0), (3,0), (4,0), (5,0), (5,1), (6,1), (7,1), (7,0),
  (8,0), (9,0), (10,0), (11,0), (11,1), (11,2), (10,2), (9,2),
  (8,2), (8,3), (7,3), (7,4), (7,5), (8,5), (9,5), (9,4),
  (10,4), (11,4), (11,5), (11,6), (10,6), (10,7), (10,8), (11,8),
  (11,9), (11,10), (10,10), (9,10), (9,9), (8,9), (8,8), (7,8),
  (7,7), (6,7), (6,6), (5,6), (5,5), (5,4), (5,3), (4,3),
  (4,2), (3,2), (2,2), (2,3), (2,4), (3,4), (3,5), (3,6),
  (3,7), (4,7), (4,8), (5,8), (5,9), (6,9), (6,10), (7,10),
  (7,11), (8,11), (8,12), (9,12), (10,12), (11,12), (11,13), (11,14),
  (10,14)]

def rank_30 : Fin 12 × Fin 30 → ℕ := rankAt 140363192015068642880767947490777286635138805943539607273078887463172152953692766437890846351555796465567614818641979997351075239222140996793206002749454383620202848726452238799091940487682575573229007814149098185574751084910693973098687787788839132264333658227651265999407336235054514772441373002150803173881495407764774933033970484620570347945782631998590568347222155423455142603621330540279785538855930720021965461547647970184826074905447269319394956574216872708773230248294112179379493950723663367890798900580530485187862895499070823562311950302071673513199829972082975810189152854252917142374814526789728973988716246714083376837255232563061999801417047209982290789200513128551835366211306912558786236241174516334870774458492799861538267250298307017878661108675962729700792339966944055959253979764477333059037704601163304640946016143599493208010078576528233819579974170954300291638020351737468398432885285398715107937094117499946025609209226029633776265826639169204858880

structure Verify_30 where
  indexed : ∀ i : Fin witness_30.length, rank_30 (witness_30.get i) = i.val+1
  chain : witness_30.IsChain Adj
  localGrid : rankGridSafe rank_30

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def verified_30 : Verify_30 := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem lower_30 : 225 ≤ a 30 :=
  le_a_of_snake (isSnake_of_rank verified_30.indexed verified_30.chain verified_30.localGrid)

def witness_36 : List (Fin 12 × Fin 36) :=
  [(5,35), (4,35), (4,34), (3,34), (2,34), (2,35), (1,35), (0,35),
  (0,34), (0,33), (1,33), (1,32), (1,31), (0,31), (0,30), (0,29),
  (1,29), (2,29), (2,30), (3,30), (3,31), (3,32), (4,32), (5,32),
  (5,33), (6,33), (6,34), (7,34), (7,35), (8,35), (9,35), (10,35),
  (11,35), (11,34), (11,33), (10,33), (9,33), (8,33), (8,32), (7,32),
  (7,31), (6,31), (6,30), (5,30), (5,29), (4,29), (4,28), (3,28),
  (3,27), (2,27), (2,26), (1,26), (1,25), (0,25), (0,24), (0,23),
  (1,23), (2,23), (2,24), (3,24), (3,25), (4,25), (4,26), (5,26),
  (5,27), (6,27), (6,28), (7,28), (7,29), (8,29), (8,30), (9,30),
  (9,31), (10,31), (11,31), (11,30), (11,29), (11,28), (11,27), (10,27),
  (9,27), (8,27), (8,26), (7,26), (7,25), (6,25), (6,24), (5,24),
  (5,23), (4,23), (4,22), (3,22), (3,21), (2,21), (2,20), (1,20),
  (1,19), (0,19), (0,18), (0,17), (1,17), (2,17), (2,18), (3,18),
  (3,19), (4,19), (4,20), (5,20), (5,21), (6,21), (6,22), (7,22),
  (7,23), (8,23), (8,24), (9,24), (9,25), (10,25), (11,25), (11,24),
  (11,23), (11,22), (11,21), (10,21), (9,21), (8,21), (8,20), (7,20),
  (7,19), (6,19), (6,18), (5,18), (5,17), (4,17), (4,16), (3,16),
  (3,15), (2,15), (2,14), (1,14), (1,13), (0,13), (0,12), (0,11),
  (1,11), (2,11), (2,12), (3,12), (3,13), (4,13), (4,14), (5,14),
  (5,15), (6,15), (6,16), (7,16), (7,17), (8,17), (8,18), (9,18),
  (9,19), (10,19), (11,19), (11,18), (11,17), (11,16), (10,16), (9,16),
  (9,15), (8,15), (8,14), (7,14), (7,13), (6,13), (6,12), (5,12),
  (5,11), (4,11), (4,10), (3,10), (3,9), (2,9), (1,9), (0,9),
  (0,8), (0,7), (1,7), (1,6), (1,5), (0,5), (0,4), (0,3),
  (0,2), (0,1), (1,1), (1,0), (2,0), (3,0), (4,0), (5,0),
  (5,1), (6,1), (7,1), (7,0), (8,0), (9,0), (10,0), (11,0),
  (11,1), (11,2), (10,2), (9,2), (8,2), (8,3), (7,3), (7,4),
  (7,5), (8,5), (9,5), (9,4), (10,4), (11,4), (11,5), (11,6),
  (10,6), (10,7), (10,8), (11,8), (11,9), (11,10), (10,10), (9,10),
  (9,9), (8,9), (8,8), (7,8), (7,7), (6,7), (6,6), (5,6),
  (5,5), (5,4), (5,3), (4,3), (4,2), (3,2), (2,2), (2,3),
  (2,4), (3,4), (3,5), (3,6), (3,7), (4,7), (4,8), (5,8),
  (5,9), (6,9), (6,10), (7,10), (7,11), (8,11), (8,12), (9,12),
  (10,12), (11,12), (11,13), (11,14), (10,14)]

def rank_36 : Fin 12 × Fin 36 → ℕ := rankAt 163942074487975055172421621384020213295399458660459800344510416402272058491465824512203929655106032743244993393701892753365923371845320578896691090336832554476440338528251569529257526049415593652276669093056546361011081202436858424194994521807026725230334971890032016345743893895317804693907918756116984395951763975459851119095463435904882068837022017134179135756249623957549656714098135040567775262261704602619141878287647671021604543395539243789278922853178810844015258109726366653674352453215837418770862303686336574557145412176988862261255157005603778014526201899029814055166639638434538738764223756069925075893231248526920496581505352858017973589417051677109993531974259421469033242688528757350528873966755093300753719874693074967903255587995233081447677363763226874388519482260399642960368992622934544465173337819615273821563150083603303359165003976288889519446435432905605882183276138587474780995124574829680425719918386076337616420383110975354463487222222110011207297622212084757567872068004067961615040520810982511574430154215623642562212417241479616918412067560518200047859250154269365199613690826125387886023037807251120340776090249758915762978486975760533504

structure Verify_36 where
  indexed : ∀ i : Fin witness_36.length, rank_36 (witness_36.get i) = i.val+1
  chain : witness_36.IsChain Adj
  localGrid : rankGridSafe rank_36

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def verified_36 : Verify_36 := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem lower_36 : 269 ≤ a 36 :=
  le_a_of_snake (isSnake_of_rank verified_36.indexed verified_36.chain verified_36.localGrid)

abbrev AffineRank := ℤ × ℤ × ℤ

def arConst (c : ℤ) : AffineRank := (c,0,0)
def arPlus (x y : AffineRank) : AffineRank := (x.1+y.1,x.2.1+y.2.1,x.2.2+y.2.2)
def arScale (k : ℤ) (x : AffineRank) : AffineRank := (k*x.1,k*x.2.1,k*x.2.2)
def arEval (x : AffineRank) (u v : ℕ) : ℤ := x.1+x.2.1*u+x.2.2*v
def arApply (coeff t j : AffineRank) : AffineRank :=
  arPlus (arConst coeff.1) (arPlus (arScale coeff.2.1 t) (arScale coeff.2.2 j))

theorem arEval_apply (coeff t j : AffineRank) (u v : ℕ) :
    arEval (arApply coeff t j) u v =
      coeff.1+coeff.2.1*arEval t u v+coeff.2.2*arEval j u v := by
  unfold arEval arApply arPlus arScale arConst
  dsimp
  ring

theorem arEval_add_const (x : AffineRank) (n : ℤ) (u v : ℕ) :
    arEval (arPlus x (arConst n)) u v = arEval x u v+n := by
  unfold arEval arPlus arConst
  dsimp
  ring

structure PeriodicShape where
  leftWidth : ℕ
  rightWidth : ℕ
  leftLabels : ℕ
  repeatLabels : ℕ
  rightLabels : ℕ

def shapeWidth (s : PeriodicShape) (z : Fin 3) : ℕ :=
  if z=0 then s.leftWidth else if z=1 then 6 else s.rightWidth

def shapeSpan (s : PeriodicShape) (n : ℕ) : ℕ :=
  s.leftWidth+6*(n+1)+s.rightWidth

def shapeAnchor (s : PeriodicShape) (z : Fin 3) (r x : ℤ) : Prop :=
  z=2 ∧ r=5 ∧ x=(s.rightWidth:ℤ)-1

instance (s : PeriodicShape) (z : Fin 3) (r x : ℤ) : Decidable (shapeAnchor s z r x) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def shapeEntry (s : PeriodicShape) (z : Fin 3) (r x : ℤ) : Option AffineRank :=
  if 0 ≤ r && r < 12 && 0 ≤ x && x < (shapeWidth s z : ℤ) then
    let bits := if z=0 then s.leftLabels else if z=1 then s.repeatLabels else s.rightLabels
    let d := (bits >>> (24*(12*x.toNat+r.toNat))) &&& (2^24-1)
    if d=0 then none else
      some (((d%1024:ℕ):ℤ)-512, ((d/1024%128:ℕ):ℤ)-64, ((d/131072%128:ℕ):ℤ)-64)
  else none

def chunkOffset (s : PeriodicShape) (n : ℕ) (z : Fin 3) (j : ℤ) : ℤ :=
  if z=0 then 0 else if z=1 then (s.leftWidth:ℤ)+6*j else (s.leftWidth:ℤ)+6*(n+1)

def layoutRank (s : PeriodicShape) (n : ℕ) (r c : ℤ) : Option ℤ :=
  let a := (s.leftWidth:ℤ)
  let t := a+6*(n+1)
  let z : Fin 3 := if c<a then 0 else if c<t then 1 else 2
  let j := if z=1 then (c-a)/6 else 0
  ((shapeEntry s z r (c-chunkOffset s n z j)).map fun v => v.1+v.2.1*n+v.2.2*j)

theorem layoutRank_inChunk (s : PeriodicShape) (n : ℕ) (z : Fin 3) (j r x : ℤ)
    (hx : 0 ≤ x ∧ x < (shapeWidth s z : ℤ))
    (hj : if z=1 then 0 ≤ j ∧ j ≤ n else j=0) :
    layoutRank s n r (chunkOffset s n z j+x) =
      (shapeEntry s z r x).map (fun v => v.1+v.2.1*n+v.2.2*j) := by
  fin_cases z <;> norm_num [shapeWidth] at hx hj ⊢
  · rw [hj]
    have ha : x < (s.leftWidth:ℤ) := hx.2
    simp [layoutRank, chunkOffset, ha]
  · have ha : ¬(s.leftWidth:ℤ)+6*j+x < s.leftWidth := by omega
    have hb : (s.leftWidth:ℤ)+6*j+x < (s.leftWidth:ℤ)+6*(n+1) := by omega
    have hdiv : ((s.leftWidth:ℤ)+6*j+x-(s.leftWidth:ℤ))/6 = j := by omega
    simp [layoutRank, chunkOffset, ha, hb, hdiv, show (s.leftWidth:ℤ)+6*j+x-((s.leftWidth:ℤ)+6*j)=x by omega]
  · rw [hj]
    have ha : ¬(s.leftWidth:ℤ)+6*(n+1)+x < s.leftWidth := by omega
    have hb : ¬(s.leftWidth:ℤ)+6*(n+1)+x < (s.leftWidth:ℤ)+6*(n+1) := by omega
    simp [layoutRank, chunkOffset, ha, hb, show (s.leftWidth:ℤ)+6*(n+1)+x-((s.leftWidth:ℤ)+6*(n+1))=x by omega]

theorem layoutRank_outside (s : PeriodicShape) (n : ℕ) (r c : ℤ)
    (h : c < 0 ∨ (shapeSpan s n : ℤ) ≤ c) : layoutRank s n r c = none := by
  unfold shapeSpan at h
  push_cast at h
  rcases h with h | h
  · have ha : c < (s.leftWidth:ℤ) := by omega
    simp [layoutRank, chunkOffset, shapeEntry, ha, show ¬0 ≤ c by omega]
  · have ha : ¬c < (s.leftWidth:ℤ) := by omega
    have hb : ¬c < (s.leftWidth:ℤ)+6*(n+1) := by omega
    have hc : ¬c-((s.leftWidth:ℤ)+6*(n+1)) < (s.rightWidth:ℤ) := by omega
    simp [layoutRank, chunkOffset, shapeEntry, shapeWidth, ha,hb,hc]

def patchJ (left : Bool) : AffineRank := if left then arConst 0 else (1,1,0)
def patchT (z : Fin 3) (left right : Bool) : AffineRank :=
  if z=1 then arPlus (patchJ left) (if right then arConst 0 else (1,0,1)) else (0,1,0)

def patchBlock (z : Fin 3) (left : Bool) : AffineRank :=
  if z=1 then patchJ left else arConst 0

def patchLabel (s : PeriodicShape) (t : AffineRank) (z : Fin 3) (j : AffineRank) (r x : ℤ) :
    Option AffineRank :=
  (shapeEntry s z r x).map fun coeff => arApply coeff t j

def shapeDr (dir : Fin 4) : ℤ := if dir=0 then -1 else if dir=1 then 1 else 0
def shapeDc (dir : Fin 4) : ℤ := if dir=2 then -1 else if dir=3 then 1 else 0

def patchNeighbor (s : PeriodicShape) (z : Fin 3) (left right : Bool)
    (r x : ℤ) (dir : Fin 4) : Option AffineRank :=
  let t := patchT z left right
  let j := patchBlock z left
  let r' := r+shapeDr dir
  let x' := x+shapeDc dir
  if x'<0 then
    if z=0 then none
    else if z=2 then patchLabel s t 1 t r' 5
    else if left then patchLabel s t 0 (arConst 0) r' ((s.leftWidth:ℤ)-1)
    else patchLabel s t 1 (arPlus j (arConst (-1))) r' 5
  else if x'<(shapeWidth s z : ℤ) then
    patchLabel s t z j r' x'
  else
    if z=2 then none
    else if z=0 then patchLabel s t 1 (arConst 0) r' 0
    else if right then patchLabel s t 2 (arConst 0) r' 0
    else patchLabel s t 1 (arPlus j (arConst 1)) r' 0

def positiveLabel (x : AffineRank) : Prop :=
  0 < x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2

instance (x : AffineRank) : Decidable (positiveLabel x) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def patchGood (s : PeriodicShape) (z : Fin 3) (left right : Bool) (r x : ℤ) : Prop :=
  match patchLabel s (patchT z left right) z (patchBlock z left) r x with
  | none => True
  | some a =>
    let next := patchNeighbor s z left right r x
    (if shapeAnchor s z r x then a=arConst 0 else positiveLabel a) ∧
    (∀ d, next d=none ∨ next d=some (arPlus a (arConst 1)) ∨
      next d=some (arPlus a (arConst (-1)))) ∧
    (¬shapeAnchor s z r x → ∃ d, next d=some (arPlus a (arConst (-1)))) ∧
    (∀ d e, next d=some (arPlus a (arConst 1)) →
      next e=some (arPlus a (arConst 1)) → d=e)

instance (s : PeriodicShape) (z : Fin 3) (left right : Bool) (r x : ℤ) :
    Decidable (patchGood s z left right r x) := by
  unfold patchGood
  split <;> infer_instance

def allPatches (s : PeriodicShape) : Prop :=
  ∀ (z : Fin 3) (left right : Bool) (r : Fin 12) (x : Fin (shapeWidth s z)),
    patchGood s z left right r.val x.val

instance (s : PeriodicShape) : Decidable (allPatches s) := by
  unfold allPatches
  infer_instance


theorem layoutRank_of_patch (s : PeriodicShape) (n : ℕ) (z : Fin 3)
    (t j : AffineRank) (r x : ℤ) (u v : ℕ)
    (ht : arEval t u v = n)
    (hx : 0 ≤ x ∧ x < (shapeWidth s z : ℤ))
    (hj : if z=1 then 0 ≤ arEval j u v ∧ arEval j u v ≤ n else arEval j u v = 0) :
    (patchLabel s t z j r x).map (fun a => arEval a u v) =
      layoutRank s n r (chunkOffset s n z (arEval j u v)+x) := by
  rw [layoutRank_inChunk _ _ _ _ _ _ hx hj]
  unfold patchLabel
  cases he : shapeEntry s z r x <;> simp [arEval_apply, ht]

theorem shapeZones (z : Fin 3) : z=0 ∨ z=1 ∨ z=2 :=
  (by decide +kernel : ∀ z : Fin 3, z=0 ∨ z=1 ∨ z=2) z

theorem patchNeighbor_eval (s : PeriodicShape) (n : ℕ)
    (hP : 0 < s.leftWidth) (hS : 0 < s.rightWidth)
    (z : Fin 3) (left right : Bool) (r x : ℤ) (u v : ℕ) (dir : Fin 4)
    (ht : arEval (patchT z left right) u v = n)
    (hx : 0 ≤ x ∧ x < (shapeWidth s z : ℤ))
    (hj : if z=1 then 0 ≤ arEval (patchBlock z left) u v ∧ arEval (patchBlock z left) u v ≤ n
      else arEval (patchBlock z left) u v = 0)
    (hl : z=1 → (left=true ↔ arEval (patchBlock z left) u v = 0))
    (hr : z=1 → (right=true ↔ arEval (patchBlock z left) u v = n)) :
    (patchNeighbor s z left right r x dir).map (fun a => arEval a u v) =
      layoutRank s n (r+shapeDr dir)
        (chunkOffset s n z (arEval (patchBlock z left) u v)+x+shapeDc dir) := by
  let t := patchT z left right
  let j := patchBlock z left
  let p := shapeDc dir
  let row := r+shapeDr dir
  have hp : -1 ≤ p ∧ p ≤ 1 := by
    dsimp [p]
    fin_cases dir <;> decide
  change (patchNeighbor s z left right r x dir).map _ =
    layoutRank s n row (chunkOffset s n z (arEval j u v)+x+p)
  have hNeg (h : x+p<0) : x+p = -1 := by omega
  have hPos (h : ¬ x+p<(shapeWidth s z : ℤ)) : x+p = (shapeWidth s z : ℤ) := by omega
  unfold patchNeighbor
  change Option.map (fun a : AffineRank => arEval a u v)
    (if x+p<0 then _ else if x+p<(shapeWidth s z:ℤ) then _ else _) = _
  by_cases hc0 : x+p<0
  · rw [if_pos hc0]
    have hc := hNeg hc0
    rcases shapeZones z with rfl | rfl | rfl
    · norm_num
      symm
      apply layoutRank_outside
      left
      change chunkOffset s n 0 (arEval (patchBlock 0 left) u v)+x+p < 0
      simp [chunkOffset]
      omega
    · have hb := hl rfl
      have hJ : 0 ≤ arEval (patchBlock 1 left) u v ∧
          arEval (patchBlock 1 left) u v ≤ n := by simpa using hj
      cases left
      · have hJ0 : 0 < arEval (patchBlock 1 false) u v := by simp at hb; omega
        have hJ' : 0 ≤ arEval (arPlus (patchBlock 1 false) (arConst (-1))) u v ∧
            arEval (arPlus (patchBlock 1 false) (arConst (-1))) u v ≤ n := by
          rw [arEval_add_const]
          omega
        simp only [show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, Bool.false_eq_true, if_false]
        rw [layoutRank_of_patch s n 1 t (arPlus (patchBlock 1 false) (arConst (-1)))
          row 5 u v ht (by simp [shapeWidth]) (by simpa using hJ')]
        simp only [chunkOffset, if_pos rfl, show (1:Fin 3) ≠ 0 by decide, if_false, arEval_add_const]
        congr 1
        dsimp [j]
        omega
      · have hJ0 : arEval (patchBlock 1 true) u v = 0 := hb.mp rfl
        simp only [show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, if_false, if_pos rfl, if_true]
        rw [layoutRank_of_patch s n 0 t (arConst 0) row ((s.leftWidth:ℤ)-1) u v ht
          (by simp [shapeWidth]; omega) (by simp [arConst,arEval])]
        simp only [chunkOffset, if_pos rfl, show (1:Fin 3) ≠ 0 by decide, if_false]
        congr 1
        dsimp [j]
        omega
    · simp only [show (2:Fin 3) ≠ 0 by decide, if_false, if_pos rfl, if_true]
      rw [layoutRank_of_patch s n 1 t t row 5 u v ht (by simp [shapeWidth])
        (by
          change 0 ≤ arEval t u v ∧ arEval t u v ≤ n
          rw [show arEval t u v=n from ht]
          omega)]
      simp only [chunkOffset, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide,
        show (1:Fin 3) ≠ 0 by decide, if_false, if_pos rfl, if_true, ht]
      congr 1
      have htt : arEval t u v = n := ht
      omega
  · rw [if_neg hc0]
    by_cases hx' : x+p<(shapeWidth s z : ℤ)
    · rw [if_pos hx', layoutRank_of_patch s n z t j row (x+p) u v ht ⟨by omega,hx'⟩ hj]
      congr 1
      dsimp [j]
      ring
    · rw [if_neg hx']
      have hc := hPos hx'
      rcases shapeZones z with rfl | rfl | rfl
      · simp only [show (0:Fin 3) ≠ 2 by decide, if_false, if_pos rfl, if_true]
        rw [layoutRank_of_patch s n 1 t (arConst 0) row 0 u v ht
          (by simp [shapeWidth]) (by simp [arConst,arEval])]
        simp only [chunkOffset, show (1:Fin 3) ≠ 0 by decide, if_false, if_pos rfl, if_true, arConst, arEval]
        simp [shapeWidth] at hc
        congr 1
        omega
      · have hb := hr rfl
        have hJ : 0 ≤ arEval (patchBlock 1 left) u v ∧
            arEval (patchBlock 1 left) u v ≤ n := by simpa using hj
        simp [shapeWidth] at hc
        cases right
        · have hJ0 : arEval (patchBlock 1 left) u v < n := by simp at hb; omega
          have hJ' : 0 ≤ arEval (arPlus (patchBlock 1 left) (arConst 1)) u v ∧
              arEval (arPlus (patchBlock 1 left) (arConst 1)) u v ≤ n := by
            rw [arEval_add_const]
            omega
          simp only [show (1:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 0 by decide, Bool.false_eq_true, if_false]
          rw [layoutRank_of_patch s n 1 t (arPlus (patchBlock 1 left) (arConst 1))
            row 0 u v ht (by simp [shapeWidth]) (by simpa using hJ')]
          simp only [chunkOffset, show (1:Fin 3) ≠ 0 by decide, if_false, if_pos rfl, if_true, arEval_add_const]
          congr 1
          dsimp [j]
          omega
        · have hJ' : arEval (patchBlock 1 left) u v = n := hb.mp rfl
          simp only [show (1:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 0 by decide, if_false, if_pos rfl, if_true]
          rw [layoutRank_of_patch s n 2 t (arConst 0) row 0 u v ht
            (by simpa [shapeWidth] using hS) (by simp [arEval,arConst])]
          simp only [chunkOffset, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide,
            show (1:Fin 3) ≠ 0 by decide, if_false, if_pos rfl, if_true]
          congr 1
          dsimp [j]
          omega
      · simp only [if_pos rfl, if_true, Option.map_none]
        symm
        apply layoutRank_outside
        right
        simp only [shapeSpan, chunkOffset, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide, if_false]
        simp [shapeWidth] at hc
        push_cast
        omega


theorem locate_chunk (s : PeriodicShape) (n : ℕ) (c : ℤ)
    (hc : 0 ≤ c ∧ c < shapeSpan s n) :
    ∃ (z : Fin 3) (j x : ℤ), 0 ≤ x ∧ x < (shapeWidth s z:ℤ) ∧
      (if z=1 then 0 ≤ j ∧ j ≤ n else j=0) ∧ c = chunkOffset s n z j+x := by
  have hs := hc.2
  unfold shapeSpan at hs
  push_cast at hs
  by_cases hl : c < (s.leftWidth:ℤ)
  · refine ⟨0,0,c,hc.1,?_,?_,?_⟩ <;> simp [shapeWidth,chunkOffset,hl]
  by_cases hm : c < (s.leftWidth:ℤ)+6*(n+1)
  · let x := (c-(s.leftWidth:ℤ))%6
    let j := (c-(s.leftWidth:ℤ))/6
    refine ⟨1,j,x,?_,?_,?_,?_⟩ <;> simp [shapeWidth, chunkOffset, x, j] <;> omega
  · let x := c-((s.leftWidth:ℤ)+6*(n+1))
    refine ⟨2,0,x,?_,?_,?_,?_⟩ <;> simp [shapeWidth, chunkOffset, x] <;> omega

theorem chunkAnchor_iff (s : PeriodicShape) (n : ℕ) (hS : 0 < s.rightWidth)
    (z : Fin 3) (j r x : ℤ)
    (hx : 0 ≤ x ∧ x < (shapeWidth s z:ℤ))
    (hj : if z=1 then 0 ≤ j ∧ j ≤ n else j=0) :
    shapeAnchor s z r x ↔ r=5 ∧ chunkOffset s n z j+x=(shapeSpan s n:ℤ)-1 := by
  rcases shapeZones z with rfl | rfl | rfl <;>
    norm_num [shapeAnchor,shapeWidth,chunkOffset,shapeSpan] at hx hj ⊢ <;> omega

theorem choose_patch (n : ℕ) (z : Fin 3) (j : ℤ)
    (hj : if z=1 then 0 ≤ j ∧ j ≤ n else j=0) :
    ∃ (left right : Bool) (u v : ℕ),
      arEval (patchT z left right) u v = n ∧
      arEval (patchBlock z left) u v = j ∧
      (z=1 → (left=true ↔ j=0)) ∧
      (z=1 → (right=true ↔ j=n)) := by
  rcases shapeZones z with rfl | rfl | rfl
  · have hj0 : j=0 := by simpa using hj
    refine ⟨true,true,n,0,?_,?_,?_,?_⟩ <;> simp [patchT,patchBlock, arEval,arConst,hj0]
  · have h := show 0≤j ∧ j≤n from by simpa using hj
    by_cases h0 : j=0 <;> by_cases hn : j=n
    · exact ⟨true,true,0,0,by simp [patchT,patchJ,arPlus,arConst,arEval]; omega,
        by simp [patchBlock,patchJ,arConst,arEval,h0],by simp [h0],by simp [hn]⟩
    · refine ⟨true,false,0,n-1,?_,?_,?_,?_⟩ <;>
        simp [patchT,patchBlock,patchJ,arPlus,arConst,arEval,h0,hn] <;> omega
    · refine ⟨false,true,n-1,0,?_,?_,?_,?_⟩ <;>
        simp [patchT,patchBlock,patchJ,arPlus,arConst,arEval,h0,hn] <;> omega
    · refine ⟨false,false,(j-1).toNat,((n:ℤ)-j-1).toNat,?_,?_,?_,?_⟩ <;>
        simp [patchT,patchBlock,patchJ,arPlus,arConst,arEval,h0,hn] <;> omega
  · have hj0 : j=0 := by simpa using hj
    refine ⟨true,true,n,0,?_,?_,?_,?_⟩ <;> simp [patchT,patchBlock, arEval,arConst,hj0]

abbrev localRankNeighbors (s : PeriodicShape) (n : ℕ) (r c : ℤ) (d : Fin 4) : Option ℤ :=
  layoutRank s n (r+shapeDr d) (c+shapeDc d)

structure RankNeighborhood (s : PeriodicShape) (n : ℕ) (r c a : ℤ) : Prop where
  nonnegative : 0 ≤ a
  atZero : a=0 ↔ r=5 ∧ c=(shapeSpan s n:ℤ)-1
  consecutive : ∀ d b, localRankNeighbors s n r c d=some b → a+1=b ∨ b+1=a
  predecessor : 0<a → ∃ d, localRankNeighbors s n r c d=some (a-1)
  uniqueSucc : ∀ d e, localRankNeighbors s n r c d=some (a+1) →
    localRankNeighbors s n r c e=some (a+1) → d=e

theorem periodic_neighborhood (s : PeriodicShape) (n : ℕ)
    (hP : 0 < s.leftWidth) (hS : 0 < s.rightWidth) (hs : allPatches s)
    (r c a : ℤ) (hr : 0 ≤ r ∧ r<12) (hc : 0 ≤ c ∧ c < shapeSpan s n)
    (ha : layoutRank s n r c = some a) :
    RankNeighborhood s n r c a := by
  obtain ⟨z,j,x,hx₀,hx₁,hj,hc'⟩ := locate_chunk s n c hc
  obtain ⟨left,right,u,v,ht,hjq,hleft,hright⟩ := choose_patch n z j hj
  have hpos : shapeAnchor s z r x ↔ r=5 ∧ c=(shapeSpan s n:ℤ)-1 := by
    rw [hc']
    exact chunkAnchor_iff s n hS z j r x ⟨hx₀,hx₁⟩ hj
  have hcheck := hs z left right ⟨r.toNat, by omega⟩ ⟨x.toNat, by omega⟩
  change patchGood s z left right ((r.toNat:ℕ):ℤ) ((x.toNat:ℕ):ℤ) at hcheck
  rw [Int.toNat_of_nonneg hr.1, Int.toNat_of_nonneg hx₀] at hcheck
  have hcenter := layoutRank_of_patch s n z (patchT z left right) (patchBlock z left) r x u v
    ht ⟨hx₀,hx₁⟩ (by rwa [hjq])
  rw [hjq, ← hc', ha] at hcenter
  have hneighbor (d : Fin 4) :
      (patchNeighbor s z left right r x d).map (fun b => arEval b u v) =
        localRankNeighbors s n r c d := by
    have := patchNeighbor_eval s n hP hS z left right r x u v d ht ⟨hx₀,hx₁⟩
      (by rwa [hjq]) (by simpa [hjq] using hleft) (by simpa [hjq] using hright)
    simpa [hjq, ← hc'] using this
  cases hq : patchLabel s (patchT z left right) z (patchBlock z left) r x with
  | none => simp [hq] at hcenter
  | some coeff =>
    simp only [patchGood,hq] at hcheck
    rw [hq, Option.map_some, Option.some.injEq] at hcenter
    have hzero : a=0 ↔ shapeAnchor s z r x := by
      by_cases hA : shapeAnchor s z r x
      · simp [hA] at hcheck
        simp [← hcenter, hcheck.1, arEval, arConst,hA]
      · have hP := hcheck.1
        rw [if_neg hA] at hP
        have hb : 0 < arEval coeff u v := by
          unfold positiveLabel at hP
          unfold arEval
          nlinarith [mul_nonneg hP.2.1 (show (0:ℤ) ≤ u by positivity),
            mul_nonneg hP.2.2 (show (0:ℤ) ≤ v by positivity)]
        exact iff_of_false (by omega) hA
    have hnon : 0 ≤ a := by
      by_cases hA : shapeAnchor s z r x
      · rw [hzero.mpr hA]
      · have he := hcheck.1
        rw [if_neg hA] at he
        unfold positiveLabel at he
        rw [← hcenter]
        unfold arEval
        nlinarith [mul_nonneg he.2.1 (show (0:ℤ) ≤ u by positivity),
          mul_nonneg he.2.2 (show (0:ℤ) ≤ v by positivity)]
    have hdiff (d : Fin 4) :
        localRankNeighbors s n r c d=none ∨
        (localRankNeighbors s n r c d=some (a+1) ∧
          patchNeighbor s z left right r x d=some (arPlus coeff (arConst 1))) ∨
        (localRankNeighbors s n r c d=some (a-1) ∧
          patchNeighbor s z left right r x d=some (arPlus coeff (arConst (-1)))) := by
      rcases hcheck.2.1 d with h | h | h
      · exact Or.inl (by rw [← hneighbor, h]; rfl)
      · exact Or.inr (Or.inl ⟨by rw [← hneighbor, h, Option.map_some, arEval_add_const,hcenter], h⟩)
      · exact Or.inr (Or.inr ⟨by rw [← hneighbor, h, Option.map_some, arEval_add_const,hcenter]; rfl, h⟩)
    refine ⟨hnon,hzero.trans hpos,?_,?_,?_⟩
    · intro d b hb
      rcases hdiff d with h | h | h <;> rw [hb] at h
      · contradiction
      · exact Or.inl (Option.some.inj h.1).symm
      · right
        have h := Option.some.inj h.1
        omega
    · intro hp
      have hA : ¬shapeAnchor s z r x := fun hA => by have := hzero.mpr hA; omega
      obtain ⟨d,hd⟩ := hcheck.2.2.1 hA
      exact ⟨d, by rw [← hneighbor,hd,Option.map_some,arEval_add_const,hcenter]; rfl⟩
    · intro d e hd he
      have claim (w : Fin 4) (hw : localRankNeighbors s n r c w=some (a+1)) :
          patchNeighbor s z left right r x w=some (arPlus coeff (arConst 1)) := by
        rcases hdiff w with h | h | h <;> rw [hw] at h
        · contradiction
        · exact h.2
        · have h := Option.some.inj h.1
          omega
      exact hcheck.2.2.2 _ _ (claim _ hd) (claim _ he)


theorem layoutRank_support {s : PeriodicShape} {n : ℕ} {r c a : ℤ}
    (h : layoutRank s n r c = some a) :
    (0 ≤ r ∧ r < 12) ∧ (0 ≤ c ∧ c < shapeSpan s n) := by
  have hrow₀ : 0 ≤ r := by
    by_contra hr
    simp [layoutRank,shapeEntry,hr] at h
  have hrow₁ : r < 12 := by
    by_contra hr
    simp [layoutRank,shapeEntry,hr] at h
  have hcol : 0 ≤ c ∧ c < shapeSpan s n := by
    by_contra hc
    have hbad : c < 0 ∨ (shapeSpan s n:ℤ) ≤ c := by omega
    rw [layoutRank_outside s n r c hbad] at h
    contradiction
  exact ⟨⟨hrow₀,hrow₁⟩,hcol⟩

def periodicCells (s : PeriodicShape) (n : ℕ) : Finset (Fin 12 × Fin (shapeSpan s n)) :=
  Finset.univ.filter fun p => (layoutRank s n p.1.val p.2.val).isSome

abbrev PeriodicCell (s : PeriodicShape) (n : ℕ) := {p // p ∈ periodicCells s n}

def periodicRank (s : PeriodicShape) (n : ℕ) (p : PeriodicCell s n) : ℕ :=
  ((layoutRank s n p.val.1.val p.val.2.val).getD 0).toNat

theorem periodicCell_label (s : PeriodicShape) (n : ℕ) (p : PeriodicCell s n) :
    ∃ a, layoutRank s n p.val.1.val p.val.2.val = some a := by
  have hp := p.property
  simp only [periodicCells, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  cases he : layoutRank s n p.val.1.val p.val.2.val with
  | none => simp [he] at hp
  | some a => exact ⟨a,rfl⟩

theorem periodicCell_of_label {s : PeriodicShape} {n : ℕ} {r c a : ℤ}
    (h : layoutRank s n r c=some a) :
    ∃ p : PeriodicCell s n, (p.val.1.val:ℤ)=r ∧ (p.val.2.val:ℤ)=c ∧ periodicRank s n p=a.toNat := by
  obtain ⟨hr,hc⟩ := layoutRank_support h
  refine ⟨⟨(⟨r.toNat,by omega⟩,⟨c.toNat,by omega⟩), ?_⟩,
    Int.toNat_of_nonneg hr.1,Int.toNat_of_nonneg hc.1,?_⟩
  · simp [periodicCells,Int.toNat_of_nonneg hr.1,Int.toNat_of_nonneg hc.1,h]
  · simp [periodicRank,Int.toNat_of_nonneg hr.1,Int.toNat_of_nonneg hc.1,h]

theorem adj_shape_dir {w : ℕ} (p q : Fin 12 × Fin w) :
    Adj p q ↔ ∃ d : Fin 4, (q.1.val:ℤ)=p.1.val+shapeDr d ∧ (q.2.val:ℤ)=p.2.val+shapeDc d := by
  unfold Adj
  constructor
  · rintro (⟨hr,hc|hc⟩|⟨hc,hr|hr⟩)
    · exact ⟨3,by simp [shapeDr,hr],by norm_num [shapeDc]; omega⟩
    · exact ⟨2,by simp [shapeDr,hr],by norm_num [shapeDc]; omega⟩
    · exact ⟨1,by norm_num [shapeDr]; omega,by simp [shapeDc,hc]⟩
    · exact ⟨0,by norm_num [shapeDr]; omega,by simp [shapeDc,hc]⟩
  · rintro ⟨d,hd,hc⟩
    have cases := (by decide +kernel : ∀ d : Fin 4, d=0 ∨ d=1 ∨ d=2 ∨ d=3) d
    rcases cases with rfl | rfl | rfl | rfl <;>
      norm_num [shapeDr,shapeDc] at hd hc <;> omega

noncomputable def periodicRanks (s : PeriodicShape) (n : ℕ) (hP : 0 < s.leftWidth)
    (hS : 0 < s.rightWidth) (hs : allPatches s)
    (hz : shapeEntry s 2 5 ((s.rightWidth:ℤ)-1)=some (0,0,0)) :
    RankedWitness (periodicCells s n) := by
  let w := periodicRank s n
  have hA : layoutRank s n 5 ((shapeSpan s n:ℤ)-1) = some 0 := by
    have hC : (shapeSpan s n:ℤ)-1 = chunkOffset s n 2 0+((s.rightWidth:ℤ)-1) := by
      simp [shapeSpan,chunkOffset]
      ring
    rw [hC, layoutRank_inChunk s n 2 0 _ _ (by simp [shapeWidth]; omega) (by simp), hz]
    simp
  have hood (p : PeriodicCell s n) :
      ∃ a, layoutRank s n p.val.1.val p.val.2.val=some a ∧
        w p=a.toNat ∧ RankNeighborhood s n p.val.1.val p.val.2.val a := by
    obtain ⟨a,ha⟩ := periodicCell_label s n p
    have hv := layoutRank_support ha
    refine ⟨a,ha,?_, periodic_neighborhood s n hP hS hs _ _ _ hv.1 hv.2 ha⟩
    simp [w,periodicRank,ha]
  refine ⟨w,?_,?_,?_,?_,?_⟩
  · obtain ⟨p,_,_,hp⟩ := periodicCell_of_label hA
    exact ⟨p,hp⟩
  · intro p q hp hq
    obtain ⟨a,ha,hea,hna⟩ := hood p
    obtain ⟨b,hb,heb,hnb⟩ := hood q
    have ha0 : a=0 := by have := hna.nonnegative; omega
    have hb0 : b=0 := by have := hnb.nonnegative; omega
    obtain ⟨hr1,hc1⟩ := hna.atZero.mp ha0
    obtain ⟨hr2,hc2⟩ := hnb.atZero.mp hb0
    apply Subtype.ext
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro p q h
    obtain ⟨d,hd,hc⟩ := (adj_shape_dir _ _).mp h
    obtain ⟨a,ha,hea,hna⟩ := hood p
    obtain ⟨b,hb,heb,hnb⟩ := hood q
    have hnext : localRankNeighbors s n p.val.1.val p.val.2.val d=some b := by
      rw [localRankNeighbors, ← hd, ← hc]
      exact hb
    have := hna.consecutive d b hnext
    have := hna.nonnegative
    have := hnb.nonnegative
    omega
  · intro p hp
    obtain ⟨a,ha,hea,hna⟩ := hood p
    have hpos : 0 < a := by omega
    obtain ⟨d,hd⟩ := hna.predecessor hpos
    obtain ⟨q,hr,hc,hq⟩ := periodicCell_of_label hd
    refine ⟨q,rankedWitness_adj_symm ((adj_shape_dir _ _).mpr ⟨d,hr,hc⟩),?_⟩
    change w q + 1 = w p
    change w q = _ at hq
    omega
  · intro p q q' h h' hp hp'
    obtain ⟨d,hd,hc⟩ := (adj_shape_dir _ _).mp h
    obtain ⟨e,he,hce⟩ := (adj_shape_dir _ _).mp h'
    obtain ⟨a,ha,hea,hna⟩ := hood p
    obtain ⟨b,hb,heb,hnb⟩ := hood q
    obtain ⟨b',hb',heb',hnb'⟩ := hood q'
    have hbA : b=a+1 := by have := hna.nonnegative; have := hnb.nonnegative; omega
    have hbB : b'=a+1 := by have := hna.nonnegative; have := hnb'.nonnegative; omega
    have hd' : localRankNeighbors s n p.val.1.val p.val.2.val d=some (a+1) := by
      rw [localRankNeighbors, ← hd, ← hc, ← hbA]; exact hb
    have he' : localRankNeighbors s n p.val.1.val p.val.2.val e=some (a+1) := by
      rw [localRankNeighbors, ← he, ← hce, ← hbB]; exact hb'
    have hh := hna.uniqueSucc d e hd' he'
    subst e
    apply Subtype.ext
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem periodic_lower (s : PeriodicShape) (n : ℕ) (hP : 0 < s.leftWidth)
    (hS : 0 < s.rightWidth) (hs : allPatches s)
    (hz : shapeEntry s 2 5 ((s.rightWidth:ℤ)-1)=some (0,0,0))
    (z : Fin 3) (r x : ℤ) (area : ℕ)
    (hx : 0 ≤ x ∧ x < (shapeWidth s z:ℤ))
    (htop : shapeEntry s z r x = some ((area:ℤ)-1,44,0)) :
    area+44*n ≤ a (shapeSpan s n) := by
  classical
  let w := periodicRanks s n hP hS hs hz
  have h : layoutRank s n r (chunkOffset s n z 0 + x) = some ((area:ℤ)-1+44*n) := by
    rw [layoutRank_inChunk s n z 0 r x hx (by split <;> simp), htop]
    simp
  obtain ⟨p,_,_,hp⟩ := periodicCell_of_label h
  change w.rank p = ((area:ℤ)-1+44*n).toNat at hp
  have hv (i : Fin (area+44*n)) : ∃ q, w.rank q=i.val :=
    w.initialSegment p (by omega)
  let f (i : Fin (area+44*n)) := (hv i).choose
  have hfin : Function.Injective f := by
    intro i j h
    apply Fin.ext
    have hi := (hv i).choose_spec
    have hj := (hv j).choose_spec
    change w.rank (f i) = i.val at hi
    change w.rank (f j) = j.val at hj
    rw [h, hj] at hi
    exact hi.symm
  have hcard := Fintype.card_le_of_injective f hfin
  obtain ⟨l,hl,hlen⟩ := w.toSnake
  exact (by simpa using hcard : area+44*n ≤ (periodicCells s n).card).trans
    (hlen ▸ le_a_of_snake hl)

def periodic0 : PeriodicShape := ⟨24, 12, 0x81b2a400000000000081b29d81b29c00000081b28481b28500000081b26581b26481b26381b2a500000000000000000081b29b81b29a00000081b28681b28700000000000000000081b2a681b2a781b2a881b2a900000081b29981b29800000081b28881b28900000000000000000000000000000081b2aa81b2ab00000081b29781b29600000081b28a81b28b00000081b2ce81b2cd81b2cc00000081b2ac81b2ad00000081b29581b29400000081b28c81b28d81b2cf00000081b2cb81b2ca00000081b2ae81b2af00000081b29381b29200000081b28e81b2d000000000000081b2c981b2c800000081b2b081b2b100000081b29181b29081b28f81b2d181b2d281b2d300000081b2c781b2c600000081b2b281b2b300000000000000000000000000000081b2d481b2d500000081b2c581b2c400000081b2b481b2b500000000000081b33781b33800000081b2d681b2d700000081b2c381b2c200000081b2b681b2b700000081b33600000000000000000081b2d881b2d900000081b2c181b2c000000081b2b881b2b981b33581b33481b33381b33200000081b2da81b2db00000081b2bf81b2be00000081b2ba00000000000000000081b33181b33000000081b2dc81b2dd00000081b2bd81b2bc81b2bb81b31181b31281b31300000081b32f81b32e00000081b2de81b2df00000000000000000081b31000000081b31481b31500000081b32d81b32c00000081b2e081b2e181b2e281b2e381b30f81b30e00000081b31681b31700000081b32b81b32a00000000000000000081b2e400000081b30d00000000000081b31881b31900000081b32981b32800000081b2e681b2e581b30b81b30c00000000000000000081b31a81b31b00000081b32700000081b2e700000081b30a00000081b30681b30581b30400000081b31c00000081b32600000081b2e881b2e981b30981b30881b30700000081b30300000081b31d00000081b32581b32400000081b2ea00000000000000000081b30181b30200000081b31e81b31f00000081b32300000081b2eb81b2fd81b2fe81b2ff81b30000000000000000000081b32081b32181b32200000081b2ec81b2fc00000000000000000081b2f681b2f581b2f400000000000000000081b2ee81b2ed81b2fb81b2fa81b2f981b2f881b2f700000081b2f381b2f281b2f181b2f081b2ef000000, 0x29b27800000000000029b27129b27000000029b25829b25900000029b23929b23829b23729b27900000000000000000029b26f29b26e00000029b25a29b25b00000000000000000029b27a29b27b29b27c29b27d00000029b26d29b26c00000029b25c29b25d00000000000000000000000000000029b27e29b27f00000029b26b29b26a00000029b25e29b25f00000029b2a229b2a129b2a000000029b28029b28100000029b26929b26800000029b26029b26129b2a300000029b29f29b29e00000029b28229b28300000029b26729b26600000029b262, 0x81022081021f81021e81021d81021c00000081020081020100000081020581020681020781022100000000000000000081021b81021a00000081020281020381020400000081020881022281022381022481022500000081021981021800000000000000000081020a81020900000000000000000081022681022700000081021781021681021500000081020b00000081024a81024981024800000081022881022900000000000081021400000081020c81020d81024b00000081024781024600000081022a81022b00000081021381021200000081020e81024c00000000000081024581024400000081022c81022d00000081021181021081020f81024d00000000000000000081024381024200000081022e81022f00000000000000000081024e81024f81025081025100000081024181024000000081023081023100000000000000000000000000000081025281025300000081023f81023e00000081023281023300000081027681027581027400000081025481025500000081023d81023c00000081023481023581027700000081027381027200000081025681025700000081023b81023a000000810236⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic0_0_false_false : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic0 0)), patchGood periodic0 0 false false p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic0_0_false_true : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic0 0)), patchGood periodic0 0 false true p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic0_0_true_false : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic0 0)), patchGood periodic0 0 true false p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic0_0_true_true : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic0 0)), patchGood periodic0 0 true true p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic0_1_false_false : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic0 1)), patchGood periodic0 1 false false p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic0_1_false_true : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic0 1)), patchGood periodic0 1 false true p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic0_1_true_false : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic0 1)), patchGood periodic0 1 true false p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic0_1_true_true : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic0 1)), patchGood periodic0 1 true true p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic0_2_false_false : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic0 2)), patchGood periodic0 2 false false p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic0_2_false_true : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic0 2)), patchGood periodic0 2 false true p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic0_2_true_false : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic0 2)), patchGood periodic0 2 true false p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic0_2_true_true : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic0 2)), patchGood periodic0 2 true true p.val q.val) := ⟨by decide +kernel⟩

theorem periodic0Good : allPatches periodic0 := by
  intro z left right
  fin_cases z <;> cases left <;> cases right

  · exact periodic0_0_false_false.down

  · exact periodic0_0_false_true.down

  · exact periodic0_0_true_false.down

  · exact periodic0_0_true_true.down

  · exact periodic0_1_false_false.down

  · exact periodic0_1_false_true.down

  · exact periodic0_1_true_false.down

  · exact periodic0_1_true_true.down

  · exact periodic0_2_false_false.down

  · exact periodic0_2_false_true.down

  · exact periodic0_2_true_false.down

  · exact periodic0_2_true_true.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic0Top : PLift (shapeEntry periodic0 0 10 14 = some (312,44,0)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic0Zero : PLift (shapeEntry periodic0 2 5 ((periodic0.rightWidth:ℤ)-1) = some (0,0,0)) := ⟨by decide +kernel⟩

def periodic1 : PeriodicShape := ⟨21, 22, 0x81930900000000000081926a81926900000081927981927a00000081928281928181930781930800000081926c81926b00000081927781927800000000000081928300000081930600000081926e81926d00000081927581927600000000000000000081928481928581930500000081926f0000008192738192740000008192f08192ef8192ee0000008192868193040000008192708192718192720000008192f28192f10000008192ed0000008192878193038193020000000000000000008192f48192f30000000000008192ec0000008192880000008193010000008192f78192f68192f50000008192e98192ea8192eb0000008192898192ff8193000000008192f80000000000008192e78192e800000000000081928b81928a8192fe0000008192fa8192f90000008192e58192e600000081928e81928d81928c0000008192fd8192fc8192fb0000008192e38192e400000081929081928f0000000000000000000000000000000000008192e18192e20000008192928192910000008192ad8192ae8192af8192dd8192de8192df8192e00000008192948192930000008192ab8192ac0000008192b08192dc0000000000000000008192968192950000008192a98192aa0000008192b28192b18192db8192da0000008192988192970000008192a78192a80000000000008192b30000000000008192d90000008192990000008192a58192a60000000000000000008192b48192b58192d78192d800000081929a0000008192a40000008192bc8192bb8192ba0000008192b68192d600000081929c81929b0000008192a30000008192bd0000008192b98192b88192b78192d500000081929d0000008192a18192a20000008192be8192bf0000000000000000008192d400000081929e81929f8192a00000000000000000008192c08192c18192c28192c38192d38192d20000000000000000008192cc8192cb8192ca0000000000000000008192c40000008192d18192d08192cf8192ce8192cd0000008192c98192c88192c78192c68192c5, 0x91931100000000000039924639924500000039925539925600000039925e39925d91930f91931000000039924839924700000039925339925400000039926039925f00000091930e00000039924a39924900000039925139925200000039926239926100000000000091930d00000039924b00000039924f39925000000039926439926300000000000000000091930c00000039924c39924d39924e00000039926639926500000039927d39927e39927f91930b91930a00000000000000000039926839926700000039927b39927c000000399280, 0x81b33a81b33981b33881b33781b33600000081020081020100000081020581020681020781b33b00000000000000000081b33581b33400000081020281020381020400000081020881b33c81b33d81b33e81b33f00000081b33381b33200000000000000000081020a81020900000000000000000081b34081b34100000081b33181b33081b32f00000081020b00000081b36481b36381b36200000081b34281b34300000000000081b32e00000081020c81020d81b36500000081b36181b36000000081b34481b34500000081b32d81b32c00000081020e81b36681b36700000081b35f81b35e00000081b34600000000000081b32b00000081020f00000081b36800000000000081b35d00000081b34700000081b32981b32a00000081021081b36a81b36900000081b35b81b35c00000081b34800000081b32800000081021281021181b36b00000081b35981b35a00000081b34a81b34900000081b32700000081021300000000000081b35781b35800000081b34c81b34b00000081b32581b32600000081021481021581b35581b35600000081b34e81b34d00000081b32381b32400000000000000000081021681b35400000081b35081b34f00000081b32181b32200000081021a81021981021881021781b35381b35281b35100000081b31f81b32000000081021c81021b00000000000000000000000000000000000081b31d81b31e00000081021e81021d00000081023581023681023700000000000081b31b81b31c00000081022081021f00000081023381023400000081023800000081b31981b31a00000081022281022100000081023181023200000081023a81023981b31781b31800000081022481022300000081022f81023000000081023c81023b00000081b31600000081022681022500000081022d81022e00000081023e81023d00000000000081b31500000081022700000081022b81022c00000081024081023f00000000000000000081b31400000081022881022981022a00000081024281024100000081025981025a81025b81b31381b31200000000000000000081024481024300000081025781025800000081025c⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic1_0_false_false : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic1 0)), patchGood periodic1 0 false false p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic1_0_false_true : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic1 0)), patchGood periodic1 0 false true p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic1_0_true_false : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic1 0)), patchGood periodic1 0 true false p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic1_0_true_true : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic1 0)), patchGood periodic1 0 true true p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic1_1_false_false : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic1 1)), patchGood periodic1 1 false false p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic1_1_false_true : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic1 1)), patchGood periodic1 1 false true p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic1_1_true_false : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic1 1)), patchGood periodic1 1 true false p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic1_1_true_true : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic1 1)), patchGood periodic1 1 true true p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic1_2_false_false : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic1 2)), patchGood periodic1 2 false false p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic1_2_false_true : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic1 2)), patchGood periodic1 2 false true p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic1_2_true_false : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic1 2)), patchGood periodic1 2 true false p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic1_2_true_true : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic1 2)), patchGood periodic1 2 true true p.val q.val) := ⟨by decide +kernel⟩

theorem periodic1Good : allPatches periodic1 := by
  intro z left right
  fin_cases z <;> cases left <;> cases right

  · exact periodic1_0_false_false.down

  · exact periodic1_0_false_true.down

  · exact periodic1_0_true_false.down

  · exact periodic1_0_true_true.down

  · exact periodic1_1_false_false.down

  · exact periodic1_1_false_true.down

  · exact periodic1_1_true_false.down

  · exact periodic1_1_true_true.down

  · exact periodic1_2_false_false.down

  · exact periodic1_2_false_true.down

  · exact periodic1_2_true_false.down

  · exact periodic1_2_true_true.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic1Top : PLift (shapeEntry periodic1 2 11 12 = some (363,44,0)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic1Zero : PLift (shapeEntry periodic1 2 5 ((periodic1.rightWidth:ℤ)-1) = some (0,0,0)) := ⟨by decide +kernel⟩

def periodic2 : PeriodicShape := ⟨15, 11, 0x81b2a300000081b29f81b29e00000081b28281b28300000081b26781b26600000081b26281b2a400000000000081b29d81b29c00000081b28481b28500000081b26581b26481b26381b2a500000000000000000081b29b81b29a00000081b28681b28700000000000000000081b2a681b2a781b2a881b2a900000081b29981b29800000081b28881b28900000000000000000000000000000081b2aa81b2ab00000081b29781b29600000081b28a81b28b00000081b2d081b2cf81b2ce00000081b2ac81b2ad00000081b29581b29400000081b28c81b28d81b2d100000081b2cd81b2cc00000081b2ae81b2af00000081b29381b29200000081b28e81b2d281b2d300000081b2cb81b2ca00000081b2b081b2b100000081b29181b29081b28f00000081b2d481b2d500000081b2c981b2c800000081b2b281b2b300000000000000000081b2ee00000081b2d681b2d700000081b2c781b2c600000081b2b481b2b500000000000081b2ed81b2ec00000081b2d800000000000081b2c581b2c400000081b2b681b2b700000000000081b2eb00000081b2d981b2da81b2db00000081b2c381b2c200000081b2b800000081b2e981b2ea00000000000000000081b2dc81b2dd00000081b2c100000081b2b981b2ba81b2e800000081b2e481b2e381b2e200000081b2de00000081b2c081b2bf00000081b2bb81b2e781b2e681b2e500000081b2e181b2e081b2df00000000000081b2be81b2bd81b2bc, 0x29b27700000029b27329b27200000029b25629b25700000029b23b29b23a00000029b23629b27800000000000029b27129b27000000029b25829b25900000029b23929b23829b23729b27900000000000000000029b26f29b26e00000029b25a29b25b00000000000000000029b27a29b27b29b27c29b27d00000029b26d29b26c00000029b25c29b25d00000000000000000000000000000029b27e29b27f00000029b26b29b26a00000029b25e29b25f00000029b2a229b2a129b2a000000029b28029b28100000029b26929b26800000029b26029b261, 0x81022081021f81021e81021d81021c00000081020081020100000081020581020681020781022100000000000000000081021b81021a00000081020281020381020400000081020881022281022381022481022500000081021981021800000000000000000081020a81020900000000000000000081022681022700000081021781021681021500000081020b00000081024a81024981024800000081022881022900000000000081021400000081020c81020d81024b00000081024781024600000081022a81022b00000081021381021200000081020e81024c00000000000081024581024400000081022c81022d00000081021181021081020f81024d00000000000000000081024381024200000081022e81022f00000000000000000081024e81024f81025081025100000081024181024000000081023081023100000000000000000000000000000081025281025300000081023f81023e00000081023281023300000081027681027581027400000081025481025500000081023d81023c000000810234810235⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic2_0_false_false : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic2 0)), patchGood periodic2 0 false false p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic2_0_false_true : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic2 0)), patchGood periodic2 0 false true p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic2_0_true_false : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic2 0)), patchGood periodic2 0 true false p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic2_0_true_true : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic2 0)), patchGood periodic2 0 true true p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic2_1_false_false : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic2 1)), patchGood periodic2 1 false false p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic2_1_false_true : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic2 1)), patchGood periodic2 1 false true p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic2_1_true_false : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic2 1)), patchGood periodic2 1 true false p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic2_1_true_true : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic2 1)), patchGood periodic2 1 true true p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic2_2_false_false : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic2 2)), patchGood periodic2 2 false false p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic2_2_false_true : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic2 2)), patchGood periodic2 2 false true p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic2_2_true_false : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic2 2)), patchGood periodic2 2 true false p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic2_2_true_true : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic2 2)), patchGood periodic2 2 true true p.val q.val) := ⟨by decide +kernel⟩

theorem periodic2Good : allPatches periodic2 := by
  intro z left right
  fin_cases z <;> cases left <;> cases right

  · exact periodic2_0_false_false.down

  · exact periodic2_0_false_true.down

  · exact periodic2_0_true_false.down

  · exact periodic2_0_true_true.down

  · exact periodic2_1_false_false.down

  · exact periodic2_1_false_true.down

  · exact periodic2_1_true_false.down

  · exact periodic2_1_true_true.down

  · exact periodic2_2_false_false.down

  · exact periodic2_2_false_true.down

  · exact periodic2_2_true_false.down

  · exact periodic2_2_true_true.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic2Top : PLift (shapeEntry periodic2 0 11 5 = some (238,44,0)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic2Zero : PLift (shapeEntry periodic2 2 5 ((periodic2.rightWidth:ℤ)-1) = some (0,0,0)) := ⟨by decide +kernel⟩

def periodic3 : PeriodicShape := ⟨16, 11, 0x81b2a300000081b29f81b29e00000081b28281b28300000081b26781b26600000081b26281b2a400000000000081b29d81b29c00000081b28481b28500000081b26581b26481b26381b2a500000000000000000081b29b81b29a00000081b28681b28700000000000000000081b2a681b2a781b2a881b2a900000081b29981b29800000081b28881b28900000000000000000000000000000081b2aa81b2ab00000081b29781b29600000081b28a81b28b00000081b2d281b2d181b2d000000081b2ac81b2ad00000081b29581b29400000081b28c81b28d81b2d300000081b2cf81b2ce00000081b2ae81b2af00000081b29381b29200000081b28e81b2d481b2d500000081b2cd81b2cc00000081b2b081b2b100000081b29181b29081b28f00000081b2d681b2d700000081b2cb81b2ca00000081b2b281b2b300000000000000000081b2f600000081b2d881b2d900000081b2c981b2c800000081b2b481b2b500000000000081b2f581b2f400000081b2da00000000000081b2c781b2c600000081b2b681b2b700000000000081b2f300000081b2db81b2dc81b2dd00000081b2c581b2c400000081b2b881b2b981b2f181b2f200000000000000000081b2de81b2df00000081b2c381b2c200000081b2ba81b2f000000081b2ea81b2e981b2e800000081b2e081b2e100000081b2c100000081b2bb81b2ef00000081b2eb00000081b2e781b2e600000081b2e200000081b2c000000081b2bc81b2ee81b2ed81b2ec00000000000081b2e581b2e481b2e300000081b2bf81b2be81b2bd, 0x29b27700000029b27329b27200000029b25629b25700000029b23b29b23a00000029b23629b27800000000000029b27129b27000000029b25829b25900000029b23929b23829b23729b27900000000000000000029b26f29b26e00000029b25a29b25b00000000000000000029b27a29b27b29b27c29b27d00000029b26d29b26c00000029b25c29b25d00000000000000000000000000000029b27e29b27f00000029b26b29b26a00000029b25e29b25f00000029b2a229b2a129b2a000000029b28029b28100000029b26929b26800000029b26029b261, 0x81022081021f81021e81021d81021c00000081020081020100000081020581020681020781022100000000000000000081021b81021a00000081020281020381020400000081020881022281022381022481022500000081021981021800000000000000000081020a81020900000000000000000081022681022700000081021781021681021500000081020b00000081024a81024981024800000081022881022900000000000081021400000081020c81020d81024b00000081024781024600000081022a81022b00000081021381021200000081020e81024c00000000000081024581024400000081022c81022d00000081021181021081020f81024d00000000000000000081024381024200000081022e81022f00000000000000000081024e81024f81025081025100000081024181024000000081023081023100000000000000000000000000000081025281025300000081023f81023e00000081023281023300000081027681027581027400000081025481025500000081023d81023c000000810234810235⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic3_0_false_false : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic3 0)), patchGood periodic3 0 false false p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic3_0_false_true : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic3 0)), patchGood periodic3 0 false true p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic3_0_true_false : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic3 0)), patchGood periodic3 0 true false p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic3_0_true_true : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic3 0)), patchGood periodic3 0 true true p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic3_1_false_false : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic3 1)), patchGood periodic3 1 false false p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic3_1_false_true : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic3 1)), patchGood periodic3 1 false true p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic3_1_true_false : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic3 1)), patchGood periodic3 1 true false p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic3_1_true_true : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic3 1)), patchGood periodic3 1 true true p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic3_2_false_false : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic3 2)), patchGood periodic3 2 false false p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic3_2_false_true : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic3 2)), patchGood periodic3 2 false true p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic3_2_true_false : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic3 2)), patchGood periodic3 2 true false p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic3_2_true_true : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic3 2)), patchGood periodic3 2 true true p.val q.val) := ⟨by decide +kernel⟩

theorem periodic3Good : allPatches periodic3 := by
  intro z left right
  fin_cases z <;> cases left <;> cases right

  · exact periodic3_0_false_false.down

  · exact periodic3_0_false_true.down

  · exact periodic3_0_true_false.down

  · exact periodic3_0_true_true.down

  · exact periodic3_1_false_false.down

  · exact periodic3_1_false_true.down

  · exact periodic3_1_true_false.down

  · exact periodic3_1_true_true.down

  · exact periodic3_2_false_false.down

  · exact periodic3_2_false_true.down

  · exact periodic3_2_true_false.down

  · exact periodic3_2_true_true.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic3Top : PLift (shapeEntry periodic3 0 11 6 = some (246,44,0)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic3Zero : PLift (shapeEntry periodic3 2 5 ((periodic3.rightWidth:ℤ)-1) = some (0,0,0)) := ⟨by decide +kernel⟩

def periodic4 : PeriodicShape := ⟨12, 22, 0x8192c700000000000081926a81926900000081927981927a0000008192828192818192c58192c600000081926c81926b0000008192778192780000000000008192830000008192c400000081926e81926d0000008192758192760000000000000000008192848192858192c300000081926f0000008192738192740000008192aa8192a98192a80000008192868192c20000008192708192718192720000008192ac8192ab0000008192a70000008192878192c18192c00000000000000000008192ae8192ad0000008192a58192a60000008192880000008192bf0000008192b18192b08192af0000000000008192a400000081928a8192898192bd8192be0000008192b20000000000008192a18192a28192a300000081928b0000008192bc0000008192b48192b300000081929f8192a000000000000000000081928c81928d8192bb0000008192b500000081929d81929e00000081929681929581929400000081928e8192ba0000008192b600000081929c00000081929881929700000081929300000081928f8192b98192b88192b700000081929b81929a819299000000000000819292819291819290, 0x9192cf00000000000039924639924500000039925539925600000039925e39925d9192cd9192ce00000039924839924700000039925339925400000039926039925f0000009192cc00000039924a3992490000003992513992520000003992623992610000000000009192cb00000039924b00000039924f3992500000003992643992630000000000000000009192ca00000039924c39924d39924e00000039926639926500000039927d39927e39927f9192c99192c800000000000000000039926839926700000039927b39927c000000399280, 0x81b2f881b2f781b2f681b2f581b2f400000081020081020100000081020581020681020781b2f900000000000000000081b2f381b2f200000081020281020381020400000081020881b2fa81b2fb81b2fc81b2fd00000081b2f181b2f000000000000000000081020a81020900000000000000000081b2fe81b2ff00000081b2ef81b2ee81b2ed00000081020b00000081b32281b32181b32000000081b30081b30100000000000081b2ec00000081020c81020d81b32300000081b31f81b31e00000081b30281b30300000081b2eb81b2ea00000081020e81b32481b32500000081b31d81b31c00000081b30400000000000081b2e900000081020f00000081b32600000000000081b31b00000081b30500000081b2e781b2e800000081021081b32881b32700000081b31981b31a00000081b30600000081b2e600000081021281021181b32900000081b31781b31800000081b30881b30700000081b2e500000081021300000000000081b31581b31600000081b30a81b30900000081b2e381b2e400000081021481021581b31381b31400000081b30c81b30b00000081b2e181b2e200000000000000000081021681b31200000081b30e81b30d00000081b2df81b2e000000081021a81021981021881021781b31181b31081b30f00000081b2dd81b2de00000081021c81021b00000000000000000000000000000000000081b2db81b2dc00000081021e81021d00000081023581023681023700000000000081b2d981b2da00000081022081021f00000081023381023400000081023800000081b2d781b2d800000081022281022100000081023181023200000081023a81023981b2d581b2d600000081022481022300000081022f81023000000081023c81023b00000081b2d400000081022681022500000081022d81022e00000081023e81023d00000000000081b2d300000081022700000081022b81022c00000081024081023f00000000000000000081b2d200000081022881022981022a00000081024281024100000081025981025a81025b81b2d181b2d000000000000000000081024481024300000081025781025800000081025c⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic4_0_false_false : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic4 0)), patchGood periodic4 0 false false p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic4_0_false_true : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic4 0)), patchGood periodic4 0 false true p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic4_0_true_false : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic4 0)), patchGood periodic4 0 true false p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic4_0_true_true : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic4 0)), patchGood periodic4 0 true true p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic4_1_false_false : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic4 1)), patchGood periodic4 1 false false p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic4_1_false_true : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic4 1)), patchGood periodic4 1 false true p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic4_1_true_false : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic4 1)), patchGood periodic4 1 true false p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic4_1_true_true : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic4 1)), patchGood periodic4 1 true true p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic4_2_false_false : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic4 2)), patchGood periodic4 2 false false p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic4_2_false_true : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic4 2)), patchGood periodic4 2 false true p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic4_2_true_false : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic4 2)), patchGood periodic4 2 true false p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic4_2_true_true : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic4 2)), patchGood periodic4 2 true true p.val q.val) := ⟨by decide +kernel⟩

theorem periodic4Good : allPatches periodic4 := by
  intro z left right
  fin_cases z <;> cases left <;> cases right

  · exact periodic4_0_false_false.down

  · exact periodic4_0_false_true.down

  · exact periodic4_0_true_false.down

  · exact periodic4_0_true_true.down

  · exact periodic4_1_false_false.down

  · exact periodic4_1_false_true.down

  · exact periodic4_1_true_false.down

  · exact periodic4_1_true_true.down

  · exact periodic4_2_false_false.down

  · exact periodic4_2_false_true.down

  · exact periodic4_2_true_false.down

  · exact periodic4_2_true_true.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic4Top : PLift (shapeEntry periodic4 2 11 12 = some (297,44,0)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic4Zero : PLift (shapeEntry periodic4 2 5 ((periodic4.rightWidth:ℤ)-1) = some (0,0,0)) := ⟨by decide +kernel⟩

def periodic5 : PeriodicShape := ⟨12, 11, 0x81b2a300000081b29f81b29e00000081b28281b28300000081b26781b26600000081b26281b2a400000000000081b29d81b29c00000081b28481b28500000081b26581b26481b26381b2a500000000000000000081b29b81b29a00000081b28681b28700000000000000000081b2a681b2a781b2a881b2a900000081b29981b29800000081b28881b28900000000000000000000000000000081b2aa81b2ab00000081b29781b29600000081b28a81b28b00000081b2ca81b2c981b2c800000081b2ac81b2ad00000081b29581b29400000081b28c81b28d81b2cb00000081b2c781b2c600000081b2ae81b2af00000081b29381b29200000081b28e81b2cc81b2cd00000081b2c581b2c400000081b2b081b2b100000081b29181b29081b28f00000081b2ce00000000000081b2c381b2c200000081b2b281b2b300000000000000000081b2d081b2cf00000000000000000081b2c181b2c000000081b2b481b2b581b2b681b2b781b2d100000081b2d581b2d681b2d700000081b2bf81b2be00000000000000000081b2b881b2d281b2d381b2d400000081b2d881b2d900000081b2bd81b2bc81b2bb81b2ba81b2b9, 0x29b27700000029b27329b27200000029b25629b25700000029b23b29b23a00000029b23629b27800000000000029b27129b27000000029b25829b25900000029b23929b23829b23729b27900000000000000000029b26f29b26e00000029b25a29b25b00000000000000000029b27a29b27b29b27c29b27d00000029b26d29b26c00000029b25c29b25d00000000000000000000000000000029b27e29b27f00000029b26b29b26a00000029b25e29b25f00000029b2a229b2a129b2a000000029b28029b28100000029b26929b26800000029b26029b261, 0x81022081021f81021e81021d81021c00000081020081020100000081020581020681020781022100000000000000000081021b81021a00000081020281020381020400000081020881022281022381022481022500000081021981021800000000000000000081020a81020900000000000000000081022681022700000081021781021681021500000081020b00000081024a81024981024800000081022881022900000000000081021400000081020c81020d81024b00000081024781024600000081022a81022b00000081021381021200000081020e81024c00000000000081024581024400000081022c81022d00000081021181021081020f81024d00000000000000000081024381024200000081022e81022f00000000000000000081024e81024f81025081025100000081024181024000000081023081023100000000000000000000000000000081025281025300000081023f81023e00000081023281023300000081027681027581027400000081025481025500000081023d81023c000000810234810235⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic5_0_false_false : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic5 0)), patchGood periodic5 0 false false p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic5_0_false_true : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic5 0)), patchGood periodic5 0 false true p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic5_0_true_false : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic5 0)), patchGood periodic5 0 true false p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic5_0_true_true : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic5 0)), patchGood periodic5 0 true true p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic5_1_false_false : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic5 1)), patchGood periodic5 1 false false p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic5_1_false_true : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic5 1)), patchGood periodic5 1 false true p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic5_1_true_false : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic5 1)), patchGood periodic5 1 true false p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic5_1_true_true : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic5 1)), patchGood periodic5 1 true true p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic5_2_false_false : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic5 2)), patchGood periodic5 2 false false p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic5_2_false_true : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic5 2)), patchGood periodic5 2 false true p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic5_2_true_false : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic5 2)), patchGood periodic5 2 true false p.val q.val) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic5_2_true_true : PLift (∀ (p : Fin 12) (q : Fin (shapeWidth periodic5 2)), patchGood periodic5 2 true true p.val q.val) := ⟨by decide +kernel⟩

theorem periodic5Good : allPatches periodic5 := by
  intro z left right
  fin_cases z <;> cases left <;> cases right

  · exact periodic5_0_false_false.down

  · exact periodic5_0_false_true.down

  · exact periodic5_0_true_false.down

  · exact periodic5_0_true_true.down

  · exact periodic5_1_false_false.down

  · exact periodic5_1_false_true.down

  · exact periodic5_1_true_false.down

  · exact periodic5_1_true_true.down

  · exact periodic5_2_false_false.down

  · exact periodic5_2_false_true.down

  · exact periodic5_2_true_false.down

  · exact periodic5_2_true_true.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic5Top : PLift (shapeEntry periodic5 0 6 0 = some (217,44,0)) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def periodic5Zero : PLift (shapeEntry periodic5 2 5 ((periodic5.rightWidth:ℤ)-1) = some (0,0,0)) := ⟨by decide +kernel⟩

-- Six residue classes of Niu, Theorem 1.

theorem periodic_lower_0 (k : ℕ) : 313+44*k ≤ a (42+6*k) := by
  have h := periodic_lower periodic0 k (by decide) (by decide) periodic0Good
    periodic0Zero.down 0 10 14 313 (by decide) periodic0Top.down
  have hw : shapeSpan periodic0 k = 42+6*k := by
    have ha : periodic0.leftWidth+6+periodic0.rightWidth = 42 := by decide
    unfold shapeSpan
    omega
  rwa [hw] at h

theorem periodic_lower_1 (k : ℕ) : 364+44*k ≤ a (49+6*k) := by
  have h := periodic_lower periodic1 k (by decide) (by decide) periodic1Good
    periodic1Zero.down 2 11 12 364 (by decide) periodic1Top.down
  have hw : shapeSpan periodic1 k = 49+6*k := by
    have ha : periodic1.leftWidth+6+periodic1.rightWidth = 49 := by decide
    unfold shapeSpan
    omega
  rwa [hw] at h

theorem periodic_lower_2 (k : ℕ) : 239+44*k ≤ a (32+6*k) := by
  have h := periodic_lower periodic2 k (by decide) (by decide) periodic2Good
    periodic2Zero.down 0 11 5 239 (by decide) periodic2Top.down
  have hw : shapeSpan periodic2 k = 32+6*k := by
    have ha : periodic2.leftWidth+6+periodic2.rightWidth = 32 := by decide
    unfold shapeSpan
    omega
  rwa [hw] at h

theorem periodic_lower_3 (k : ℕ) : 247+44*k ≤ a (33+6*k) := by
  have h := periodic_lower periodic3 k (by decide) (by decide) periodic3Good
    periodic3Zero.down 0 11 6 247 (by decide) periodic3Top.down
  have hw : shapeSpan periodic3 k = 33+6*k := by
    have ha : periodic3.leftWidth+6+periodic3.rightWidth = 33 := by decide
    unfold shapeSpan
    omega
  rwa [hw] at h

theorem periodic_lower_4 (k : ℕ) : 298+44*k ≤ a (40+6*k) := by
  have h := periodic_lower periodic4 k (by decide) (by decide) periodic4Good
    periodic4Zero.down 2 11 12 298 (by decide) periodic4Top.down
  have hw : shapeSpan periodic4 k = 40+6*k := by
    have ha : periodic4.leftWidth+6+periodic4.rightWidth = 40 := by decide
    unfold shapeSpan
    omega
  rwa [hw] at h

theorem periodic_lower_5 (k : ℕ) : 218+44*k ≤ a (29+6*k) := by
  have h := periodic_lower periodic5 k (by decide) (by decide) periodic5Good
    periodic5Zero.down 0 6 0 218 (by decide) periodic5Top.down
  have hw : shapeSpan periodic5 k = 29+6*k := by
    have ha : periodic5.leftWidth+6+periodic5.rightWidth = 29 := by decide
    unfold shapeSpan
    omega
  rwa [hw] at h

theorem prediction_le_a (n : ℕ) : prediction n ≤ a n := by
  have hmod : n%6<6 := Nat.mod_lt _ (by decide)
  interval_cases hres : n%6
  · by_cases hn : n < 42
    · have hcases : n=0 ∨ n=6 ∨ n=12 ∨ n=18 ∨ n=24 ∨ n=30 ∨ n=36 := by omega
      rcases hcases with he | he | he | he | he | he | he <;> subst n
      · exact (by simp [prediction_zero])
      · exact lower_6
      · exact lower_12
      · exact lower_18
      · exact lower_24
      · exact lower_30
      · exact lower_36
    · let k := (n-42)/6
      have h : n=42+6*k := by dsimp [k]; omega
      have hv : prediction n=313+44*k := by
        unfold prediction
        simp [show ¬n<13 by omega, hres, residueValues]
        omega
      rw [hv,h]
      exact periodic_lower_0 k
  · by_cases hn : n < 49
    · have hcases : n=1 ∨ n=7 ∨ n=13 ∨ n=19 ∨ n=25 ∨ n=31 ∨ n=37 ∨ n=43 := by omega
      rcases hcases with he | he | he | he | he | he | he | he <;> subst n
      · exact lower_1
      · exact lower_7
      · exact lower_13
      · exact lower_19
      · exact lower_25
      · exact lower_31
      · exact lower_37
      · exact lower_43
    · let k := (n-49)/6
      have h : n=49+6*k := by dsimp [k]; omega
      have hv : prediction n=364+44*k := by
        unfold prediction
        simp [show ¬n<13 by omega, hres, residueValues]
        omega
      rw [hv,h]
      exact periodic_lower_1 k
  · by_cases hn : n < 32
    · have hcases : n=2 ∨ n=8 ∨ n=14 ∨ n=20 ∨ n=26 := by omega
      rcases hcases with he | he | he | he | he <;> subst n
      · exact lower_2
      · exact lower_8
      · exact lower_14
      · exact lower_20
      · exact lower_26
    · let k := (n-32)/6
      have h : n=32+6*k := by dsimp [k]; omega
      have hv : prediction n=239+44*k := by
        unfold prediction
        simp [show ¬n<13 by omega, hres, residueValues]
        omega
      rw [hv,h]
      exact periodic_lower_2 k
  · by_cases hn : n < 33
    · have hcases : n=3 ∨ n=9 ∨ n=15 ∨ n=21 ∨ n=27 := by omega
      rcases hcases with he | he | he | he | he <;> subst n
      · exact lower_3
      · exact lower_9
      · exact lower_15
      · exact lower_21
      · exact lower_27
    · let k := (n-33)/6
      have h : n=33+6*k := by dsimp [k]; omega
      have hv : prediction n=247+44*k := by
        unfold prediction
        simp [show ¬n<13 by omega, hres, residueValues]
        omega
      rw [hv,h]
      exact periodic_lower_3 k
  · by_cases hn : n < 40
    · have hcases : n=4 ∨ n=10 ∨ n=16 ∨ n=22 ∨ n=28 ∨ n=34 := by omega
      rcases hcases with he | he | he | he | he | he <;> subst n
      · exact lower_4
      · exact lower_10
      · exact lower_16
      · exact lower_22
      · exact lower_28
      · exact lower_34
    · let k := (n-40)/6
      have h : n=40+6*k := by dsimp [k]; omega
      have hv : prediction n=298+44*k := by
        unfold prediction
        simp [show ¬n<13 by omega, hres, residueValues]
        omega
      rw [hv,h]
      exact periodic_lower_4 k
  · by_cases hn : n < 29
    · have hcases : n=5 ∨ n=11 ∨ n=17 ∨ n=23 := by omega
      rcases hcases with he | he | he | he <;> subst n
      · exact lower_5
      · exact lower_11
      · exact lower_17
      · exact lower_23
    · let k := (n-29)/6
      have h : n=29+6*k := by dsimp [k]; omega
      have hv : prediction n=218+44*k := by
        unfold prediction
        simp [show ¬n<13 by omega, hres, residueValues]
        omega
      rw [hv,h]
      exact periodic_lower_5 k


def scoreField (x i : ℕ) : ℕ := x / 512^i % 512

theorem scoreField_succ (x i : ℕ) :
    scoreField x (i+1) = scoreField (x/512) i := by
  simp [scoreField, Nat.div_div_eq_div_mul, pow_succ']

theorem scoreField_lt (x i : ℕ) : scoreField x i < 512 :=
  Nat.mod_lt _ (by decide)

theorem scoreField_add (a b : ℕ)
    (h : ∀ i, scoreField a i + scoreField b i < 512) (i : ℕ) :
    scoreField (a+b) i = scoreField a i + scoreField b i := by
  induction i generalizing a b with
  | zero =>
    have h₀ := h 0
    simp only [scoreField, pow_zero, Nat.div_one] at h₀ ⊢
    omega
  | succ i ih =>
    simp only [scoreField_succ]
    have h₀ := h 0
    simp only [scoreField, pow_zero, Nat.div_one] at h₀
    rw [show (a+b)/512 = a/512+b/512 by omega]
    apply ih
    intro j
    simpa only [scoreField_succ] using h (j+1)

theorem scoreField_scale (k a : ℕ) (h : ∀ i, k * scoreField a i < 512) (i : ℕ) :
    scoreField (k*a) i = k * scoreField a i := by
  induction k generalizing i with
  | zero => simp [scoreField]
  | succ k ih =>
    rw [Nat.succ_mul]
    have hh (j : ℕ) : k * scoreField a j < 512 := by
      have h₀ := h j
      rw [Nat.succ_mul] at h₀
      omega
    rw [scoreField_add _ _ (fun j => by rw [ih hh j]; simpa only [Nat.succ_mul] using h j),
      ih hh i, Nat.succ_mul]

theorem scoreField_bits (x i bit : ℕ) :
    (scoreField x i).testBit bit = (x.testBit (bit+9*i) && decide (bit < 9)) := by
  unfold scoreField
  rw [show (512 : ℕ) = 2^9 by decide, ← pow_mul, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Bool.and_comm]

theorem scoreField_and (x y i : ℕ) :
    scoreField (x &&& y) i = scoreField x i &&& scoreField y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j < 9 <;> simp [scoreField_bits, Nat.testBit_land, h]

theorem scoreField_xor (x y i : ℕ) :
    scoreField (x ^^^ y) i = scoreField x i ^^^ scoreField y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j < 9 <;> simp [scoreField_bits, Nat.testBit_xor, h]

theorem scoreField_or (x y i : ℕ) :
    scoreField (x ||| y) i = scoreField x i ||| scoreField y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j < 9 <;> simp [scoreField_bits, Nat.testBit_lor, h]

theorem scoreField_shr (x d i : ℕ) :
    scoreField (x >>> (9*d)) i = scoreField x (i+d) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [scoreField_bits, Nat.testBit_shiftRight]
  rw [show 9*d + (j + 9*i) = j + 9*(i+d) by omega]

theorem scoreField_shl (x d i : ℕ) :
    scoreField (x <<< (9*d)) i = if i < d then 0 else scoreField x (i-d) := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j < 9
  · by_cases h₀ : i < d
    · have h₁ : j + 9*i < 9*d := by omega
      simp [scoreField_bits, Nat.testBit_shiftLeft, h, h₀, show ¬9*d ≤ j+9*i by omega]
    · have h₁ : 9*d ≤ j + 9*i := by omega
      simp [scoreField_bits, Nat.testBit_shiftLeft, h₀, h, h₁,
        show j + 9*i - 9*d = j + 9*(i-d) by omega]
  · by_cases hi : i < d <;> simp [scoreField_bits, h, hi]

def fieldShift (x : ℕ) (d : ℤ) : ℕ :=
  if 0 ≤ d then x >>> (9*d.natAbs) else x <<< (9*d.natAbs)

theorem scoreField_shift (x i j : ℕ) (d : ℤ) (h : (j : ℤ) = i+d) :
    scoreField (fieldShift x d) i = scoreField x j := by
  unfold fieldShift
  split
  · rw [scoreField_shr, show i+d.natAbs = j by omega]
  · rw [scoreField_shl, if_neg (by omega), show i-d.natAbs = j by omega]

theorem scoreField_zero_above {x i w : ℕ} (hx : x < 512^w) (hi : w ≤ i) :
    scoreField x i = 0 := by
  unfold scoreField
  rw [Nat.div_eq_of_lt (hx.trans_le (Nat.pow_le_pow_right (by decide) hi)), Nat.zero_mod]

theorem scoreField_concat {lo hi width : ℕ} (h : lo < 512^width) (i : ℕ) :
    scoreField (lo + 512^width * hi) i =
      if i < width then scoreField lo i else scoreField hi (i-width) := by
  have he : 512^width * hi = hi <<< (9*width) := by
    rw [Nat.shiftLeft_eq, pow_mul, Nat.mul_comm]
    rfl
  rw [he, scoreField_add]
  · rw [scoreField_shl]
    split
    · simp
    · rename_i hneg
      rw [scoreField_zero_above h (by omega : width ≤ i), zero_add]
  · intro j
    rw [scoreField_shl]
    split
    · simpa using scoreField_lt lo j
    · rename_i hneg
      simpa [scoreField_zero_above h (by omega : width ≤ j)] using scoreField_lt hi (j-width)

def packedBlocks (val width copies : ℕ) : ℕ :=
  val * ((512^(width*copies)-1)/(512^width-1))

theorem packedBlocks_succ (val width n : ℕ) (hw : 0 < width) :
    packedBlocks val width (n+1) = val + 512^width * packedBlocks val width n := by
  have hp : 2 ≤ 512^width := by
    have : 512^1 ≤ 512^width := Nat.pow_le_pow_right (by decide) hw
    norm_num at this
    omega
  unfold packedBlocks
  simp_rw [pow_mul, ← Nat.geomSum_eq hp]
  rw [Finset.sum_range_succ', pow_zero]
  simp_rw [pow_succ', ← Finset.mul_sum]
  ring

theorem scoreField_block {val width : ℕ} (hw : 0 < width) (hv : val < 512^width) (n i : ℕ) :
    scoreField (packedBlocks val width n) i =
      if i < width*n then scoreField val (i%width) else 0 := by
  induction n generalizing i with
  | zero => simp [packedBlocks, scoreField]
  | succ n ih =>
    rw [packedBlocks_succ _ _ _ hw, scoreField_concat hv]
    by_cases hi : i < width
    · have h₀ : i < width*(n+1) := hi.trans_le (Nat.le_mul_of_pos_right _ (by omega))
      rw [if_pos hi, if_pos h₀, Nat.mod_eq_of_lt hi]
    · have hl : width ≤ i := by omega
      have hiff : i-width < width*n ↔ i < width*(n+1) := by
        rw [Nat.mul_succ]
        omega
      rw [if_neg hi, ih]
      have he : (i-width) % width = i % width := by
        have h := Nat.add_mod (i-width) width width
        rw [Nat.sub_add_cancel hl, Nat.mod_self, add_zero, Nat.mod_mod] at h
        exact h.symm
      simp only [hiff, he]

def repeatedFields (val n : ℕ) : ℕ := packedBlocks val 1 n

theorem scoreField_repeat (val : ℕ) (hv : val < 512) (n i : ℕ) :
    scoreField (repeatedFields val n) i = if i < n then val else 0 := by
  rw [repeatedFields, scoreField_block (by decide) (by simpa using hv)]
  simp [scoreField, Nat.mod_one, Nat.mod_eq_of_lt hv]

def packedUnits : ℕ := eval% (repeatedFields 1 (3^12))

set_option maxHeartbeats 0 in
def packedUnitsCorrect : PLift (packedUnits = repeatedFields 1 (3^12)) := ⟨by decide +kernel⟩

theorem scoreField_units (i : ℕ) :
    scoreField packedUnits i = if i < 3^12 then 1 else 0 :=
  packedUnitsCorrect.down.symm ▸ scoreField_repeat 1 (by decide) _ _

def lowerFields : ℕ := eval% (repeatedFields 127 (3^12))

set_option maxHeartbeats 0 in
def lowerFieldsCorrect : PLift (lowerFields = repeatedFields 127 (3^12)) := ⟨by decide +kernel⟩

theorem scoreField_lower (i : ℕ) :
    scoreField lowerFields i = if i < 3^12 then 127 else 0 :=
  lowerFieldsCorrect.down.symm ▸ scoreField_repeat 127 (by decide) _ _

theorem scoreField_masked_le (x i : ℕ) :
    scoreField (x &&& lowerFields) i ≤ 127 := by
  rw [scoreField_and, scoreField_lower]
  split
  · exact Nat.and_le_right
  · simp

def packedCompareValue (a b : ℕ) (d c : ℤ) : ℕ :=
  let x := a &&& lowerFields
  let y := fieldShift b d &&& lowerFields
  x + (lowerFields ^^^ y) + (129-c).toNat * packedUnits

theorem xor127_eq (x : ℕ) (h : x ≤ 127) : 127 ^^^ x = 127 - x := by
  have tool : ∀ j : Fin 128, 127 ^^^ j.val = 127 - j.val := by decide +kernel
  exact tool ⟨x, by omega⟩

theorem scoreField_compare (a b i : ℕ) (d c : ℤ) (hc : -30 ≤ c ∧ c ≤ 30)
    (hi : i < 3^12) :
    scoreField (packedCompareValue a b d c) i =
      scoreField (a &&& lowerFields) i +
      (127 - scoreField (fieldShift b d &&& lowerFields) i) + (129-c).toNat := by
  have hu (j : ℕ) : scoreField packedUnits j ≤ 1 := by
    rw [scoreField_units]; split <;> omega
  have hx := scoreField_masked_le a
  have hy := scoreField_masked_le (fieldShift b d)
  have hl (j : ℕ) : scoreField (lowerFields ^^^ (fieldShift b d &&& lowerFields)) j ≤ 127 := by
    rw [scoreField_xor, scoreField_lower]
    split
    · rw [xor127_eq _ (hy j)]
      omega
    · have he : scoreField (fieldShift b d &&& lowerFields) j = 0 := by
        rw [scoreField_and, scoreField_lower, if_neg ‹_›]
        simp
      simp [he]
  have hs (j : ℕ) : scoreField ((129-c).toNat * packedUnits) j ≤ 159 := by
    rw [scoreField_scale]
    · have ht : (129-c).toNat ≤ 159 := by omega
      have := Nat.mul_le_mul_left (129-c).toNat (hu j)
      simpa using this.trans (by simpa using ht)
    · intro k
      rw [scoreField_units]
      split <;> simp <;> omega
  unfold packedCompareValue
  rw [scoreField_add, scoreField_add, scoreField_xor, scoreField_lower, if_pos hi,
    xor127_eq _ (hy i), scoreField_scale, scoreField_units, if_pos hi, Nat.mul_one]
  · intro j
    have := hu j
    rw [scoreField_units] at *
    split <;> simp <;> omega
  · intro j
    have := hx j
    have := hl j
    omega
  · intro j
    rw [scoreField_add _ _ (fun k => by have := hx k; have := hl k; omega)]
    have := hx j
    have := hl j
    have := hs j
    omega

def packedCheck (a b mask : ℕ) (d c : ℤ) : Bool :=
  let choose := mask &&& (256*packedUnits)
  ((packedCompareValue a b d c) &&& choose)==choose

def packedScore (x i : ℕ) : ℤ :=
  (scoreField (x &&& lowerFields) i : ℤ) - 64

theorem shift_lowerField (b i j : ℕ) (d : ℤ) (h : (j : ℤ) = i+d)
    (hi : i < 3^12) (hj : j < 3^12) :
    scoreField (fieldShift b d &&& lowerFields) i =
      scoreField (b &&& lowerFields) j := by
  rw [scoreField_and, scoreField_and, scoreField_shift _ _ _ _ h,
    scoreField_lower, scoreField_lower, if_pos hi, if_pos hj]

theorem packedCheck_sound {a b mask i j : ℕ} {d c : ℤ}
    (h : packedCheck a b mask d c = true) (hc : -30 ≤ c ∧ c ≤ 30)
    (hi : i < 3^12) (hj : j < 3^12) (hd : (j : ℤ) = i+d)
    (hm : scoreField mask i = 511) :
    packedScore b j + c ≤ packedScore a i := by
  have hguard : scoreField (256*packedUnits) i = 256 := by
    rw [scoreField_scale _ _ (fun j => by rw [scoreField_units]; split <;> decide),
      scoreField_units, if_pos hi]
  unfold packedCheck at h
  have he := congrArg (fun x : ℕ => scoreField x i) (beq_iff_eq.mp h)
  simp only [scoreField_and, hm, hguard] at he
  have hm' : (511 &&& 256 : ℕ) = 256 := by decide
  rw [hm', scoreField_compare _ _ _ _ _ hc hi, shift_lowerField _ _ _ _ hd hi hj] at he
  have ha := scoreField_masked_le a i
  have hb := scoreField_masked_le b j
  have hnum : ∀ u : Fin 512, u.val &&& 256 = 256 → 256 ≤ u.val := by decide +kernel
  have ht : scoreField (a &&& lowerFields) i +
        (127-scoreField (b &&& lowerFields) j) + (129-c).toNat < 512 := by omega
  have hge := hnum ⟨_, ht⟩ he
  simp only [Fin.val_mk] at hge
  unfold packedScore
  omega


def radixDigit (s row : ℕ) : ℕ := s / 3^row % 3

def digitFields (row d : ℕ) : ℕ :=
  let w := 3^row
  packedBlocks ((repeatedFields 511 w) <<< (9*(w*d))) (w*3) (3^(11-row))

theorem repeatedFull (w : ℕ) : repeatedFields 511 w = 512^w-1 := by
  unfold repeatedFields packedBlocks
  simp only [pow_one, one_mul]
  change 511*((512^w-1)/511) = _
  rw [Nat.mul_comm, Nat.div_mul_cancel]
  exact Nat.sub_one_dvd_pow_sub_one 512 w

theorem digitFields_hit {row d i : ℕ} (hr : row < 12) (hi : i < 3^12)
    (hj : radixDigit i row = d) : scoreField (digitFields row d) i = 511 := by
  let w := 3^row
  have hw : 0 < w := by dsimp [w]; positivity
  have hd : d < 3 := hj ▸ Nat.mod_lt _ (by decide)
  have hm : i % (w*3) / w = d := by
    rw [Nat.mod_mul_right_div_self]
    exact hj
  have hgl := Nat.div_add_mod' (i%(w*3)) w
  rw [hm, Nat.mul_comm d w] at hgl
  have hol : w*d ≤ i % (w*3) := by omega
  have hou : i % (w*3) - w*d < w := by
    have hlt := Nat.mod_lt (i%(w*3)) hw
    omega
  have hs : (repeatedFields 511 w <<< (9*(w*d))) < 512^(w*3) := by
    rw [Nat.shiftLeft_eq, repeatedFull, show (2:ℕ)^(9*(w*d)) = 512^(w*d) by
      rw [pow_mul]; rfl]
    have hn : 512^w - 1 < 512^w := Nat.sub_lt (by positivity) (by decide)
    calc
      _ < 512^w * 512^(w*d) := Nat.mul_lt_mul_of_pos_right hn (by positivity)
      _ = 512^(w+w*d) := by rw [pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.mul_le_mul_left w (show d+1 ≤ 3 by omega)])
  have hsize : w*3*3^(11-row) = 3^12 := by
    dsimp [w]
    rw [← pow_succ, ← pow_add]
    rw [show row+1+(11-row) = 12 by omega]
    decide
  unfold digitFields
  change scoreField (packedBlocks (_ <<< (9*(w*d))) (w*3) (3^(11-row))) i = 511
  rw [scoreField_block (by positivity) hs, hsize, if_pos hi, scoreField_shl, if_neg (by omega),
    scoreField_repeat 511 (by decide), if_pos hou]


def digitFieldsTable : List (List ℕ) := eval%
  ((List.range 12).map fun row => [digitFields row 0,digitFields row 1,digitFields row 2])

def cachedDigitFields (row d : ℕ) : ℕ := ((digitFieldsTable[row]?).getD [])[d]?.getD 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def digitFieldsTableCorrect : PLift (∀ (r : Fin 12) (d : Fin 3),
    cachedDigitFields r.val d.val = digitFields r.val d.val) := ⟨by decide +kernel⟩

theorem cachedDigitFields_hit {row d i : ℕ} (hr : row < 12) (hi : i < 3^12)
    (hj : radixDigit i row = d) : scoreField (cachedDigitFields row d) i = 511 := by
  have hd : d < 3 := hj ▸ Nat.mod_lt _ (by decide)
  rw [digitFieldsTableCorrect.down ⟨row,hr⟩ ⟨d,hd⟩]
  exact digitFields_hit hr hi hj


abbrev CapFrame := ℕ × ℕ × ℕ × ℕ

def frameGet (v : CapFrame) (w high : Bool) : ℕ :=
  if high then if w then v.2.2.2 else v.2.2.1 else if w then v.2.1 else v.1

def frameOf (f : Bool → Bool → ℕ) : CapFrame :=
  (f false false, f true false, f false true, f true true)

def frameMerge (f : ℕ → ℕ → ℕ) (x y : CapFrame) : CapFrame :=
  frameOf fun w h => f (frameGet x w h) (frameGet y w h)

def precedingRow (row : Fin 12) : ℕ := (row.val+11)%12

def capCharge (penalty : ℤ) (row : Fin 12) (bit : Bool) (links : ℕ) : ℤ :=
  3*(bitNat bit : ℤ) + penalty*((links : ℤ) - (bitNat bit : ℤ)) -
    (if row.val = 11 then 22 else 0)

def localCaseMask (row : Fin 12) (l up : Fin 4) : ℕ :=
  cachedDigitFields row.val l.val &&&
    cachedDigitFields (precedingRow row) (capSlot up).val

def localDelta (row : Fin 12) (l up : Fin 4) (out : LocalOutcome) : ℤ :=
  ((capSlot out.current).val - (l.val : ℤ)) * (3:ℤ)^row.val +
    ((capSlot out.retainedAbove).val - ((capSlot up).val : ℤ)) * (3:ℤ)^(precedingRow row)

structure CapRule where
  left : Fin 4
  above : Fin 4
  west : Bool
  bit : Bool
  out : LocalOutcome

def capRules (row : Fin 12) : List CapRule :=
  (List.finRange 4).flatMap fun l =>
    if l.val > 2 then [] else
    (List.finRange 4).flatMap fun a =>
      if row.val = 0 && a.val > 2 then [] else
      [false,true].flatMap fun w =>
        [false,true].filterMap fun b =>
          (lagRule row l a w b).map (CapRule.mk l a w b)

theorem mem_capRules {r : Fin 12} {l a : Fin 4} {w b : Bool} {o : LocalOutcome}
    (hl : l.val ≤ 2) (ha : r.val = 0 → a.val ≤ 2) (ho : lagRule r l a w b = some o) :
    CapRule.mk l a w b o ∈ capRules r := by
  unfold capRules
  apply List.mem_flatMap.mpr
  refine ⟨l, by simp, ?_⟩
  rw [if_neg (by omega)]
  apply List.mem_flatMap.mpr
  refine ⟨a, by simp, ?_⟩
  have hf : (r.val == 0 && decide (a.val > 2)) = false := by
    by_cases hr : r.val = 0
    · simp [hr, show ¬a.val > 2 by have := ha hr; omega]
    · simp [hr]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at *
  rw [if_neg (by intro h; have := ha h.1; omega)]
  apply List.mem_flatMap.mpr
  refine ⟨w, by cases w <;> simp, ?_⟩
  apply List.mem_filterMap.mpr
  exact ⟨b, by cases b <;> simp, by simp [ho]⟩

def CapRule.source (q : CapRule) (f : CapFrame) : ℕ :=
  frameGet f q.west (q.above == 3)

def CapRule.target (q : CapRule) (f : CapFrame) : ℕ :=
  frameGet f q.out.priorWest (q.out.current == 3)

def checkCapRow (penalty : ℤ) (row : Fin 12) (src tgt : CapFrame) : Bool :=
  (capRules row).all fun q =>
    packedCheck (q.source src) (q.target tgt) (localCaseMask row q.left q.above)
      (localDelta row q.left q.above q.out) (capCharge penalty row q.bit q.out.links)

theorem checkedCapRule {penalty : ℤ} {r : Fin 12} {l a : Fin 4} {w b : Bool} {o : LocalOutcome}
    {src tgt : CapFrame} {i j : ℕ}
    (h : checkCapRow penalty r src tgt = true) (hl : l.val ≤ 2)
    (ha : r.val = 0 → a.val ≤ 2) (ho : lagRule r l a w b = some o)
    (hc : -30 ≤ capCharge penalty r b o.links ∧ capCharge penalty r b o.links ≤ 30)
    (hi : i < 3^12) (hj : j < 3^12) (hd : (j : ℤ) = i + localDelta r l a o)
    (hleft : radixDigit i r.val = l.val)
    (hup : radixDigit i (precedingRow r) = (capSlot a).val) :
    packedScore (frameGet tgt o.priorWest (o.current == 3)) j + capCharge penalty r b o.links ≤
      packedScore (frameGet src w (a == 3)) i := by
  have ht := List.all_eq_true.mp h _ (mem_capRules hl ha ho)
  apply packedCheck_sound ht hc hi hj hd
  change scoreField (cachedDigitFields r.val l.val &&& cachedDigitFields (precedingRow r) (capSlot a).val) i = 511
  have hrow : precedingRow r < 12 := Nat.mod_lt _ (by decide)
  rw [scoreField_and, cachedDigitFields_hit r.isLt hi hleft, cachedDigitFields_hit hrow hi hup]
  decide

def emptyFrame : CapFrame :=
  frameOf fun _ _ => 64*packedUnits

def fieldwiseMax (a b : ℕ) : ℕ :=
  let mask := (((b + 256*packedUnits - a) &&& (256*packedUnits)) >>> 8)*511
  a ^^^ ((a ^^^ b) &&& mask)

def capBack (penalty : ℤ) (row : Fin 12) (target : CapFrame) : CapFrame :=
  let rules := capRules row
  frameOf fun w high =>
    rules.foldl (fun value q =>
      if q.west == w && (q.above == 3) == high then
        let mask := localCaseMask row q.left q.above
        let weight := capCharge penalty row q.bit q.out.links
        let adjusted := fieldShift (q.target target) (localDelta row q.left q.above q.out) &&& mask
        let chosen := mask &&& packedUnits
        fieldwiseMax value (adjusted + weight.toNat*chosen - (-weight).toNat*chosen)
      else value) 0

def capBackColumn (penalty : ℤ) (target : CapFrame) : CapFrame :=
  (List.finRange 12).foldr (capBack penalty) target

abbrev PhaseSeeds := CapFrame × CapFrame × CapFrame × CapFrame × CapFrame × CapFrame

def absorbPhase (seed : PhaseSeeds) (p : ℕ) (next : CapFrame) : PhaseSeeds :=
  (if p=0 then frameMerge fieldwiseMax seed.1 next else seed.1,
   if p=1 then frameMerge fieldwiseMax seed.2.1 next else seed.2.1,
   if p=2 then frameMerge fieldwiseMax seed.2.2.1 next else seed.2.2.1,
   if p=3 then frameMerge fieldwiseMax seed.2.2.2.1 next else seed.2.2.2.1,
   if p=4 then frameMerge fieldwiseMax seed.2.2.2.2.1 next else seed.2.2.2.2.1,
   if p=5 then frameMerge fieldwiseMax seed.2.2.2.2.2 next else seed.2.2.2.2.2)

def generatePhases : ℕ → ℕ → CapFrame → PhaseSeeds → PhaseSeeds
  | 0, _, _, found => found
  | k+1, d, previous, found =>
    let next := capBackColumn 7 previous
    generatePhases k (d+1) next (absorbPhase found (d%6) next)

def seedPhases : PhaseSeeds :=
  let z : CapFrame := (0,0,0,0)
  generatePhases 36 1 emptyFrame (emptyFrame,z,z,z,z,z)


def radixCode (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, f i * 3^i

theorem radixCode_succ (f : ℕ → ℕ) (n : ℕ) :
    radixCode f (n+1) = f 0 + 3 * radixCode (fun i => f (i+1)) n := by
  unfold radixCode
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, mul_one, pow_succ']
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem radixCode_lt_pow (f : ℕ → ℕ) (n : ℕ) (h : ∀ j, f j < 3) :
    radixCode f n < 3^n := by
  induction n generalizing f with
  | zero => simp [radixCode]
  | succ n ih =>
    rw [radixCode_succ, pow_succ']
    have := ih (fun i => f (i+1)) (fun i => h (i+1))
    have := h 0
    omega

theorem radixDigit_radixCode (f : ℕ → ℕ) (n row : ℕ) (hr : row < n)
    (h : ∀ j, f j < 3) : radixDigit (radixCode f n) row = f row := by
  induction n generalizing f row with
  | zero => omega
  | succ n ih =>
    rw [radixCode_succ]
    cases row with
    | zero =>
      have h₀ := h 0
      unfold radixDigit
      norm_num
      omega
    | succ row =>
      unfold radixDigit
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      have hdiv : (f 0 + 3*radixCode (fun i => f (i+1)) n)/3 =
          radixCode (fun i => f (i+1)) n := by
        have h₀ := h 0
        omega
      rw [hdiv]
      exact ih _ _ (by omega) (fun i => h (i+1))

def physicalIndex (r : Fin 12) (p : ℕ) : ℕ := 2+(p+13-r.val)%12

theorem physicalIndex_slot (board : GridOccupancy) (r : Fin 12) (c : ℤ)
    (p : ℕ) (hp : p < 12) :
    sweepDigits board r c (physicalIndex r p) = sweepSlot board r c p := by
  have hh : (r.val + physicalIndex r p + 9) % 12 = p := by
    unfold physicalIndex
    have := r.isLt
    omega
  have ha : 2 ≤ physicalIndex r p := by unfold physicalIndex; omega
  have hb : physicalIndex r p < 14 := by unfold physicalIndex; omega
  simp [sweepDigits, show physicalIndex r p ≠ 0 by omega, show physicalIndex r p ≠ 1 by omega, hb, hh]

theorem physicalIndex_above (r : Fin 12) : physicalIndex r (precedingRow r) = 2 := by
  have := r.isLt
  unfold physicalIndex precedingRow
  omega

theorem physicalIndex_left (r : Fin 12) : physicalIndex r r.val = 3 := by
  have := r.isLt
  unfold physicalIndex
  omega

theorem physicalIndex_move (r : Fin 12) (p : ℕ) (hp : p < 12) :
    physicalIndex (nextRow r) p =
      if p = r.val then 2 else
      if p = precedingRow r then 13 else physicalIndex r p - 1 := by
  have hr := r.isLt
  unfold physicalIndex precedingRow
  simp only [nextRow, Fin.val_ofNat]
  split_ifs <;> omega

theorem precedingRow_ne (r : Fin 12) : precedingRow r ≠ r.val := by
  unfold precedingRow
  have := r.isLt
  omega

theorem sweepSlot_move (board : GridOccupancy) (hs : rowSupport board)
    (r : Fin 12) (c : ℤ) (p : ℕ) (hp : p < 12) :
    sweepSlot board (nextRow r) (nextColumn r c) p =
      if p = r.val then (gridOutcome board r c).current
      else if p = precedingRow r then (gridOutcome board r c).retainedAbove
      else sweepSlot board r c p := by
  rw [← physicalIndex_slot board (nextRow r) (nextColumn r c) p hp,
    ← gridNextDigits board hs, physicalIndex_move r p hp]
  by_cases hl : p = r.val
  · simp [hl, nextDigits]
  · by_cases ha : p = precedingRow r
    · simp [ha, precedingRow_ne r, nextDigits, alignDigits]
    · have hh : 4 ≤ physicalIndex r p ∧ physicalIndex r p < 14 := by
        have hr := r.isLt
        unfold physicalIndex precedingRow at *
        omega
      have h0 : physicalIndex r p - 1 ≠ 0 := by omega
      have h1 : physicalIndex r p - 1 ≠ 1 := by omega
      have h2 : physicalIndex r p - 1 ≠ 2 := by omega
      have h13 : physicalIndex r p - 1 ≠ 13 := by omega
      rw [if_neg hl, if_neg ha, if_neg hl, if_neg ha]
      simp [nextDigits, alignDigits, h0, h1, h2, h13,
        show physicalIndex r p - 1 + 1 = physicalIndex r p by omega,
        physicalIndex_slot board r c p hp]

def scanCapIndex (board : GridOccupancy) (r : Fin 12) (c : ℤ) : ℕ :=
  radixCode (fun p => (capSlot (sweepSlot board r c p)).val) 12

theorem scanCapIndex_lt (board : GridOccupancy) (r : Fin 12) (c : ℤ) :
    scanCapIndex board r c < 3^12 :=
  radixCode_lt_pow _ _ (fun j => by have := capped_port_val (sweepSlot board r c j); omega)

theorem scanCapIndex_digit (board : GridOccupancy) (r : Fin 12) (c : ℤ) (p : ℕ) (hp : p < 12) :
    radixDigit (scanCapIndex board r c) p = (capSlot (sweepSlot board r c p)).val :=
  radixDigit_radixCode _ _ _ hp (fun j => by have := capped_port_val (sweepSlot board r c j); omega)

theorem scanCapIndex_delta (board : GridOccupancy) (hs : rowSupport board)
    (r : Fin 12) (c : ℤ) :
    (scanCapIndex board (nextRow r) (nextColumn r c) : ℤ) =
      (scanCapIndex board r c : ℤ) +
      localDelta r (sweepDigits board r c 3) (sweepDigits board r c 2) (gridOutcome board r c) := by
  have hl := physicalIndex_slot board r c r.val r.isLt
  rw [physicalIndex_left] at hl
  have ha := physicalIndex_slot board r c (precedingRow r) (Nat.mod_lt _ (by decide))
  rw [physicalIndex_above] at ha
  rw [hl, ha]
  suffices he :
      (scanCapIndex board (nextRow r) (nextColumn r c) : ℤ) - (scanCapIndex board r c : ℤ) =
        localDelta r (sweepSlot board r c r.val) (sweepSlot board r c (precedingRow r)) (gridOutcome board r c)
    by omega
  unfold scanCapIndex radixCode localDelta
  push_cast
  rw [← Finset.sum_sub_distrib]
  let deltaL : ℤ :=
    (((capSlot (gridOutcome board r c).current).val : ℤ) - (sweepSlot board r c r.val).val) * 3^r.val
  let deltaA : ℤ :=
    (((capSlot (gridOutcome board r c).retainedAbove).val : ℤ) - (capSlot (sweepSlot board r c (precedingRow r))).val) *
      3^(precedingRow r)
  have hn : precedingRow r ≠ r.val := precedingRow_ne r
  have hsum : (∑ i ∈ Finset.range 12, (((capSlot (sweepSlot board (nextRow r) (nextColumn r c) i)).val : ℤ) * 3^i
        - ((capSlot (sweepSlot board r c i)).val : ℤ) * 3^i)) =
      ∑ i ∈ Finset.range 12, ((if i=r.val then deltaL else 0) + (if i=precedingRow r then deltaA else 0)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [sweepSlot_move board hs r c i (Finset.mem_range.mp hi)]
    by_cases hiL : i = r.val
    · subst i
      have he : capSlot (sweepSlot board r c r.val) = sweepSlot board r c r.val := by
        rw [← hl, sweep_left]
        exact capSlot_idempotent _
      simp [deltaL, hn.symm, he, sub_mul]
    · by_cases hiA : i = precedingRow r
      · subst i
        simp [deltaA, hn, sub_mul]
      · simp [hiL, hiA]
  rw [hsum, Finset.sum_add_distrib]
  have hpr : precedingRow r < 12 := Nat.mod_lt _ (by decide)
  have he : capSlot (sweepSlot board r c r.val) = sweepSlot board r c r.val := by
    rw [← hl, sweep_left]
    exact capSlot_idempotent _
  simp [r.isLt, hpr, deltaL, deltaA]

def scanFrameScore (table : CapFrame) (board : GridOccupancy) (r : Fin 12) (c : ℤ) : ℤ :=
  packedScore (frameGet table (sweepWest board r c) (sweepDigits board r c 2 == 3))
    (scanCapIndex board r c)

theorem sweepFlags_move (board : GridOccupancy) (hs : rowSupport board) (r : Fin 12) (c : ℤ) :
    sweepWest board (nextRow r) (nextColumn r c) = (gridOutcome board r c).priorWest ∧
    sweepDigits board (nextRow r) (nextColumn r c) 2 = (gridOutcome board r c).current := by
  rw [← gridNextDigits board hs]
  refine ⟨?_, by simp [nextDigits]⟩
  have h := congrArg Fin.val (congrFun (gridNextDigits board hs r c) 1)
  change (bitNat (gridOutcome board r c).priorWest) % 4 =
    (bitNat (sweepWest board (nextRow r) (nextColumn r c))) % 4 at h
  cases hsA : (gridOutcome board r c).priorWest <;>
    cases hsB : sweepWest board (nextRow r) (nextColumn r c) <;>
    simp_all [bitNat]

theorem capCharge_range {penalty : ℤ} (hp : penalty=5 ∨ penalty=7)
    (r : Fin 12) (b : Bool) (links : ℕ) (hl : links ≤ 2) :
    -30 ≤ capCharge penalty r b links ∧ capCharge penalty r b links ≤ 30 := by
  rcases hp with rfl | rfl <;>
    cases b <;> by_cases h : r.val = 11 <;>
    simp [capCharge, bitNat, h] <;> omega

theorem capGrid_step {penalty : ℤ} (hp : penalty=5 ∨ penalty=7)
    {src tgt : CapFrame} {r : Fin 12}
    (h : checkCapRow penalty r src tgt = true)
    (board : GridOccupancy) (hd : degreeBound board) (hs : rowSupport board) (hq : noSquares board)
    (c : ℤ) :
    scanFrameScore tgt board (nextRow r) (nextColumn r c) +
        capCharge penalty r (board r.val c) (gridOutcome board r c).links ≤
      scanFrameScore src board r c := by
  unfold scanFrameScore
  rw [(sweepFlags_move board hs r c).1, (sweepFlags_move board hs r c).2]
  have hr := sweep_rule_of_grid board hd hs hq r c
  have hl : (gridOutcome board r c).links ≤ 2 := by
    unfold gridOutcome incomingLinks
    simp only
    split <;> simp [bitNat] <;> split <;> split <;> omega
  apply checkedCapRule h (left_port_capped board r c) (first_row_above_capped board r c) hr
    (capCharge_range hp _ _ _ hl) (scanCapIndex_lt _ _ _) (scanCapIndex_lt _ _ _)
    (scanCapIndex_delta board hs r c)
  · rw [scanCapIndex_digit _ _ _ _ r.isLt, ← physicalIndex_slot board r c r.val r.isLt,
      physicalIndex_left, sweep_left, capSlot_idempotent]
  · have hrow : precedingRow r < 12 := Nat.mod_lt _ (by decide)
    rw [scanCapIndex_digit _ _ _ _ hrow,
      ← physicalIndex_slot board r c (precedingRow r) hrow, physicalIndex_above]


def capScanReward (penalty : ℤ) (board : GridOccupancy) (i : ℕ) : ℤ :=
  capCharge penalty (scanRow i) (board (scanRow i).val (scanColumn i))
    (gridOutcome board (scanRow i) (scanColumn i)).links

def capScanWeight (penalty : ℤ) (board : GridOccupancy) (i : ℕ) : ℤ :=
  ∑ j ∈ Finset.range i, capScanReward penalty board j

def capScanDeficit (board : GridOccupancy) (i : ℕ) : ℤ :=
  ∑ j ∈ Finset.range i, (((gridOutcome board (scanRow j) (scanColumn j)).links : ℤ) -
    bitNat (board (scanRow j).val (scanColumn j)))

theorem capScan_sum (penalty : ℤ) (board : GridOccupancy) (n : ℕ) :
    capScanWeight penalty board (n*12) =
      3*((∑ p : Fin 12 × Fin n, bitNat (board p.1.val p.2.val)) : ℕ) +
      penalty*capScanDeficit board (n*12) - 22*n ∧
    capScanDeficit board (n*12) =
      ((∑ p : Fin 12 × Fin n, incomingLinks board p.1.val p.2.val) : ℕ) -
      ((∑ p : Fin 12 × Fin n, bitNat (board p.1.val p.2.val)) : ℕ) := by
  unfold capScanWeight capScanDeficit
  have hrect (f : Fin 12 → ℤ → ℤ) :
      (∑ j ∈ Finset.range (n*12), f (scanRow j) (scanColumn j)) =
        ∑ p : Fin 12 × Fin n, f p.1 p.2.val := by
    rw [← Fin.sum_univ_eq_sum_range]
    calc
      _ = ∑ p : Fin n × Fin 12, f p.2 p.1.val := by
        symm
        refine Fintype.sum_equiv (finProdFinEquiv : Fin n × Fin 12 ≃ Fin (n*12)) _ _ ?_
        intro p
        change _ = f (scanRow (p.2.val+12*p.1.val)) (scanColumn (p.2.val+12*p.1.val))
        have hr : scanRow (p.2.val+12*p.1.val) = p.2 := by
          apply Fin.ext
          simp [scanRow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.2.isLt]
        have hc : scanColumn (p.2.val+12*p.1.val) = (p.1.val : ℤ) := by
          simp [scanColumn, Nat.add_mul_div_left _ _ (by decide : 0 < 12), Nat.div_eq_of_lt p.2.isLt]
        rw [hr, hc]
      _ = _ := Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl
  have hlinks := hrect (fun r c => (incomingLinks board r.val c : ℤ))
  have hbits := hrect (fun r c => (bitNat (board r.val c) : ℤ))
  have hlast := hrect (fun r _ => if r.val=11 then (22:ℤ) else 0)
  have hcol : (∑ p : Fin 12 × Fin n, if p.1.val = 11 then (22:ℤ) else 0) = 22*n := by
    rw [Fintype.sum_prod_type_right]
    simp [sum_last_row, mul_comm]
  rw [hcol] at hlast
  simp only [capScanReward, capCharge, gridOutcome, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum] at *
  push_cast
  rw [hlinks, hbits, hlast]
  simp

theorem snake_capScan {n : ℕ} {l : List (Fin 12 × Fin n)} (hl : IsSnake l)
    (hne : 0 < l.length) (penalty : ℤ) :
    capScanWeight penalty (snakeBoard l) (n*12) = 3*(l.length:ℤ)-22*n-penalty ∧
    capScanDeficit (snakeBoard l) (n*12) = -1 := by
  obtain ⟨h₁,h₂⟩ := capScan_sum penalty (snakeBoard l) n
  change capScanDeficit (snakeBoard l) (n*12) =
    ((∑ p : Fin 12 × Fin n, gridIncoming (snakeBoard l) p.1.val p.2.val) : ℕ) -
    ((∑ p : Fin 12 × Fin n, bitNat (snakeBoard l p.1.val p.2.val)) : ℕ) at h₂
  rw [snakeBoard_area hl, snakeBoard_sum_incoming hl hne, Nat.cast_sub (by omega : 1 ≤ l.length)] at h₂
  have h₃ : capScanDeficit (snakeBoard l) (n*12) = -1 := by simpa using h₂
  rw [snakeBoard_area hl, h₃] at h₁
  exact ⟨by rw [h₁]; ring, h₃⟩

theorem scoreAt_emptyFrame (board : GridOccupancy) (r : Fin 12) (c : ℤ) :
    scanFrameScore emptyFrame board r c = 0 := by
  unfold scanFrameScore emptyFrame frameGet frameOf packedScore
  have hi := scanCapIndex_lt board r c
  split <;> split <;>
    rw [scoreField_and, scoreField_lower, if_pos hi,
      scoreField_scale _ _ (fun j => by rw [scoreField_units]; split <;> decide),
      scoreField_units, if_pos hi] <;> decide

theorem capScanStart_eq (table : CapFrame) (board : GridOccupancy) (n : ℕ)
    (h : columnSupport board n) : scanFrameScore table board 0 0 = packedScore table.1 0 := by
  have hzero := sweep_support_0 board n h
  have hw : sweepWest board 0 0 = false := h _ _ (by omega)
  have hi : scanCapIndex board 0 0 = 0 := by
    unfold scanCapIndex radixCode
    apply Finset.sum_eq_zero
    intro p hp
    have he := physicalIndex_slot board 0 0 p (Finset.mem_range.mp hp)
    rw [hzero] at he
    simp [← he, capSlot]
  simp [scanFrameScore, hzero, hw, hi, frameGet]

theorem capScan_segment (penalty : ℤ) (hp : penalty=5 ∨ penalty=7)
    (board : GridOccupancy) (hd : degreeBound board) (hs : rowSupport board) (hq : noSquares board)
    (frames : ℕ → CapFrame) (start length : ℕ)
    (hc : ∀ i, start ≤ i → i < start+length →
      checkCapRow penalty (scanRow i) (frames i) (frames (i+1)) = true) :
    scanFrameScore (frames (start+length)) board (scanRow (start+length)) (scanColumn (start+length)) +
      capScanWeight penalty board (start+length) ≤
    scanFrameScore (frames start) board (scanRow start) (scanColumn start) +
      capScanWeight penalty board start := by
  induction length with
  | zero => simp
  | succ length ih =>
    have hprev := ih (fun i hi hlt => hc i hi (by omega))
    have hnext := capGrid_step hp (hc (start+length) (by omega) (by omega)) board hd hs hq
      (scanColumn (start+length))
    rw [← scanRow_next, ← scanColumn_next] at hnext
    change _ + capScanReward penalty board (start+length) ≤ _ at hnext
    rw [show start+(length+1) = start+length+1 by omega, capScanWeight, Finset.sum_range_succ]
    change _ + (capScanWeight penalty board (start+length) +
      capScanReward penalty board (start+length)) ≤ _
    omega


def fastScore (x i : ℕ) : ℤ :=
  ((((x >>> (9*i)) &&& 127 : ℕ)) : ℤ)-64

theorem fastScore_eq (x i : ℕ) (hi : i < 3^12) : fastScore x i = packedScore x i := by
  unfold fastScore packedScore
  rw [scoreField_and, scoreField_lower, if_pos hi, scoreField]
  have hp : (512 : ℕ)^i = 2^(9*i) := by rw [pow_mul]; rfl
  rw [hp, ← Nat.shiftRight_eq_div_pow]
  have hdiv : 128 ∣ (512 : ℕ) := by decide
  rw [show (127 : ℕ) = 2^7-1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    Nat.and_two_pow_sub_one_eq_mod]
  exact congrArg (fun k : ℕ => (k:ℤ)-64) (Nat.mod_mod_of_dvd _ hdiv).symm

abbrev PrefixState := ℕ × Bool × Bool × ℤ × ℤ × ℕ

def pIndex (s : PrefixState) := s.1
def pWest (s : PrefixState) := s.2.1
def pHigh (s : PrefixState) := s.2.2.1
def pWeight (s : PrefixState) := s.2.2.2.1
def pDeficit (s : PrefixState) := s.2.2.2.2.1
def pBoard (s : PrefixState) := s.2.2.2.2.2

def startPrefix : PrefixState := (0,false,false,0,0,0)

def prefixMove (i : ℕ) (bit : Bool) (s : PrefixState) : Option PrefixState := do
  let r := scanRow i
  let l := Fin.ofNat 4 (radixDigit (pIndex s) r.val)
  let a := if pHigh s then 3 else Fin.ofNat 4 (radixDigit (pIndex s) (precedingRow r))
  let out ← lagRule r l a (pWest s) bit
  return (((pIndex s : ℤ)+localDelta r l a out).toNat, out.priorWest, out.current == 3,
    pWeight s + capCharge 5 r bit out.links,
    pDeficit s + ((out.links:ℤ)-(bitNat bit:ℤ)),
    pBoard s ||| (if bit then 2^i else 0))

def prefixRoom (table : CapFrame) (s : PrefixState) : ℤ :=
  pWeight s + fastScore (frameGet table (pWest s) (pHigh s)) (pIndex s)

def nextPrefixes (cut : ℤ) (table : CapFrame) (i : ℕ) (xs : List PrefixState) :
    List PrefixState :=
  xs.flatMap fun s => [false,true].filterMap fun b =>
    (prefixMove i b s).filter (fun u => decide (cut ≤ prefixRoom table u))

def scanBit (board : GridOccupancy) (i : ℕ) : Bool :=
  board (scanRow i).val (scanColumn i)

def prefixWord (board : GridOccupancy) : ℕ → ℕ
  | 0 => 0
  | i+1 => prefixWord board i ||| (if scanBit board i then 2^i else 0)

theorem prefixWord_spec (board : GridOccupancy) (i j : ℕ) :
    (prefixWord board i).testBit j = if j < i then scanBit board j else false := by
  induction i with
  | zero => simp [prefixWord]
  | succ i ih =>
    rw [prefixWord, Nat.testBit_lor, ih]
    by_cases hj : j = i
    · subst j
      cases h : scanBit board i <;> simp [h]
    · by_cases hr : j < i
      · cases h : scanBit board i <;> simp [h, hr, show j < i+1 by omega, Nat.testBit_two_pow_of_ne (Ne.symm hj)]
      · cases h : scanBit board i <;> simp [h, hr, show ¬ j < i+1 by omega, Nat.testBit_two_pow_of_ne (Ne.symm hj)]

def gridPrefix (board : GridOccupancy) (i : ℕ) : PrefixState :=
  let r := scanRow i
  let c := scanColumn i
  (scanCapIndex board r c, sweepWest board r c, sweepDigits board r c 2 == 3,
    capScanWeight 5 board i, capScanDeficit board i, prefixWord board i)

theorem gridPrefix_start (board : GridOccupancy) (n : ℕ) (hs : columnSupport board n) :
    gridPrefix board 0 = startPrefix := by
  have hzero := sweep_support_0 board n hs
  have hw : sweepWest board 0 0 = false := hs _ _ (by omega)
  have hi : scanCapIndex board 0 0 = 0 := by
    unfold scanCapIndex radixCode
    apply Finset.sum_eq_zero
    intro p hp
    have he := physicalIndex_slot board 0 0 p (Finset.mem_range.mp hp)
    rw [hzero] at he
    simp [← he, capSlot]
  change (scanCapIndex board 0 0, sweepWest board 0 0, sweepDigits board 0 0 2 == 3,
    capScanWeight 5 board 0, capScanDeficit board 0, prefixWord board 0) = _
  simp [hi, hw, hzero, prefixWord, capScanWeight, capScanDeficit, startPrefix]

theorem uncapDigit (d : Fin 4) :
    (if d == 3 then 3 else Fin.ofNat 4 (capSlot d).val) = d := by decide +revert

theorem prefixMove_grid (board : GridOccupancy)
    (hd : degreeBound board) (hs : rowSupport board) (hq : noSquares board) (i : ℕ) :
    prefixMove i (scanBit board i) (gridPrefix board i) = some (gridPrefix board (i+1)) := by
  let r := scanRow i
  let c := scanColumn i
  have hleft : radixDigit (scanCapIndex board r c) r.val = (sweepDigits board r c 3).val := by
    rw [scanCapIndex_digit _ _ _ _ r.isLt, ← physicalIndex_slot board r c r.val r.isLt,
      physicalIndex_left, sweep_left, capSlot_idempotent]
  have hlt : precedingRow r < 12 := Nat.mod_lt _ (by decide)
  have habove : radixDigit (scanCapIndex board r c) (precedingRow r) =
      (capSlot (sweepDigits board r c 2)).val := by
    rw [scanCapIndex_digit _ _ _ _ hlt, ← physicalIndex_slot board r c (precedingRow r) hlt,
      physicalIndex_above]
  have hmove := sweep_rule_of_grid board hd hs hq r c
  have hidx := scanCapIndex_delta board hs r c
  have hflags := sweepFlags_move board hs r c
  have hr : scanRow (i+1) = nextRow r := scanRow_next i
  have hc : scanColumn (i+1) = nextColumn r c := scanColumn_next i
  unfold prefixMove gridPrefix pIndex pWest pHigh pWeight pDeficit pBoard
  dsimp only [r, c] at hleft habove hmove hidx hflags ⊢
  rw [hleft, habove, uncapDigit]
  simp only [Fin.ofNat_val_eq_self]
  change _ = _
  simp only [scanBit] at *
  rw [hmove]
  simp only [bind, Option.bind, pure, Option.some.injEq]
  rw [hr, hc, ← hidx, Int.toNat_natCast, hflags.1, hflags.2]
  simp only [capScanWeight, capScanDeficit, Finset.sum_range_succ, prefixWord,
    capScanReward, scanBit]
  rfl

theorem prefixRoom_grid (table : CapFrame) (board : GridOccupancy) (i : ℕ) :
    prefixRoom table (gridPrefix board i) =
      capScanWeight 5 board i + scanFrameScore table board (scanRow i) (scanColumn i) := by
  unfold prefixRoom gridPrefix pWeight pWest pHigh pIndex scanFrameScore
  rw [fastScore_eq _ _ (scanCapIndex_lt _ _ _)]

theorem gridPrefix_mem (table : ℕ → CapFrame) (cut : ℤ) (board : GridOccupancy)
    (hd : degreeBound board) (hs : rowSupport board) (hq : noSquares board)
    (n : ℕ) (hb : columnSupport board n) (xs : ℕ → List PrefixState)
    (hx₀ : xs 0 = [startPrefix]) (hx : ∀ i < n*12, xs (i+1) = nextPrefixes cut (table (i+1)) i (xs i))
    (hroom : ∀ i ≤ n*12, cut ≤ prefixRoom (table i) (gridPrefix board i)) :
    ∀ i ≤ n*12, gridPrefix board i ∈ xs i := by
  intro i hi
  induction i with
  | zero => simp [hx₀, gridPrefix_start board n hb]
  | succ i ih =>
    rw [hx i (by omega)]
    apply List.mem_flatMap.mpr
    refine ⟨gridPrefix board i, ih (by omega), ?_⟩
    apply List.mem_filterMap.mpr
    refine ⟨scanBit board i, by cases scanBit board i <;> simp, ?_⟩
    simp [prefixMove_grid board hd hs hq, hroom _ hi]

def finiteCap0 : CapFrame := emptyFrame

set_option maxRecDepth 4096 in
def finiteCap1 : CapFrame := eval% (capBack 5 11 finiteCap0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap1Ok : PLift (checkCapRow 5 11 finiteCap1 finiteCap0 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap2 : CapFrame := eval% (capBack 5 10 finiteCap1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap2Ok : PLift (checkCapRow 5 10 finiteCap2 finiteCap1 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap3 : CapFrame := eval% (capBack 5 9 finiteCap2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap3Ok : PLift (checkCapRow 5 9 finiteCap3 finiteCap2 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap4 : CapFrame := eval% (capBack 5 8 finiteCap3)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap4Ok : PLift (checkCapRow 5 8 finiteCap4 finiteCap3 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap5 : CapFrame := eval% (capBack 5 7 finiteCap4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap5Ok : PLift (checkCapRow 5 7 finiteCap5 finiteCap4 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap6 : CapFrame := eval% (capBack 5 6 finiteCap5)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap6Ok : PLift (checkCapRow 5 6 finiteCap6 finiteCap5 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap7 : CapFrame := eval% (capBack 5 5 finiteCap6)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap7Ok : PLift (checkCapRow 5 5 finiteCap7 finiteCap6 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap8 : CapFrame := eval% (capBack 5 4 finiteCap7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap8Ok : PLift (checkCapRow 5 4 finiteCap8 finiteCap7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap9 : CapFrame := eval% (capBack 5 3 finiteCap8)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap9Ok : PLift (checkCapRow 5 3 finiteCap9 finiteCap8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap10 : CapFrame := eval% (capBack 5 2 finiteCap9)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap10Ok : PLift (checkCapRow 5 2 finiteCap10 finiteCap9 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap11 : CapFrame := eval% (capBack 5 1 finiteCap10)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap11Ok : PLift (checkCapRow 5 1 finiteCap11 finiteCap10 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap12 : CapFrame := eval% (capBack 5 0 finiteCap11)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap12Ok : PLift (checkCapRow 5 0 finiteCap12 finiteCap11 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap13 : CapFrame := eval% (capBack 5 11 finiteCap12)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap13Ok : PLift (checkCapRow 5 11 finiteCap13 finiteCap12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap14 : CapFrame := eval% (capBack 5 10 finiteCap13)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap14Ok : PLift (checkCapRow 5 10 finiteCap14 finiteCap13 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap15 : CapFrame := eval% (capBack 5 9 finiteCap14)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap15Ok : PLift (checkCapRow 5 9 finiteCap15 finiteCap14 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap16 : CapFrame := eval% (capBack 5 8 finiteCap15)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap16Ok : PLift (checkCapRow 5 8 finiteCap16 finiteCap15 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap17 : CapFrame := eval% (capBack 5 7 finiteCap16)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap17Ok : PLift (checkCapRow 5 7 finiteCap17 finiteCap16 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap18 : CapFrame := eval% (capBack 5 6 finiteCap17)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap18Ok : PLift (checkCapRow 5 6 finiteCap18 finiteCap17 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap19 : CapFrame := eval% (capBack 5 5 finiteCap18)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap19Ok : PLift (checkCapRow 5 5 finiteCap19 finiteCap18 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap20 : CapFrame := eval% (capBack 5 4 finiteCap19)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap20Ok : PLift (checkCapRow 5 4 finiteCap20 finiteCap19 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap21 : CapFrame := eval% (capBack 5 3 finiteCap20)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap21Ok : PLift (checkCapRow 5 3 finiteCap21 finiteCap20 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap22 : CapFrame := eval% (capBack 5 2 finiteCap21)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap22Ok : PLift (checkCapRow 5 2 finiteCap22 finiteCap21 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap23 : CapFrame := eval% (capBack 5 1 finiteCap22)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap23Ok : PLift (checkCapRow 5 1 finiteCap23 finiteCap22 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap24 : CapFrame := eval% (capBack 5 0 finiteCap23)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap24Ok : PLift (checkCapRow 5 0 finiteCap24 finiteCap23 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap25 : CapFrame := eval% (capBack 5 11 finiteCap24)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap25Ok : PLift (checkCapRow 5 11 finiteCap25 finiteCap24 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap26 : CapFrame := eval% (capBack 5 10 finiteCap25)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap26Ok : PLift (checkCapRow 5 10 finiteCap26 finiteCap25 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap27 : CapFrame := eval% (capBack 5 9 finiteCap26)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap27Ok : PLift (checkCapRow 5 9 finiteCap27 finiteCap26 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap28 : CapFrame := eval% (capBack 5 8 finiteCap27)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap28Ok : PLift (checkCapRow 5 8 finiteCap28 finiteCap27 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap29 : CapFrame := eval% (capBack 5 7 finiteCap28)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap29Ok : PLift (checkCapRow 5 7 finiteCap29 finiteCap28 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap30 : CapFrame := eval% (capBack 5 6 finiteCap29)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap30Ok : PLift (checkCapRow 5 6 finiteCap30 finiteCap29 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap31 : CapFrame := eval% (capBack 5 5 finiteCap30)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap31Ok : PLift (checkCapRow 5 5 finiteCap31 finiteCap30 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap32 : CapFrame := eval% (capBack 5 4 finiteCap31)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap32Ok : PLift (checkCapRow 5 4 finiteCap32 finiteCap31 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap33 : CapFrame := eval% (capBack 5 3 finiteCap32)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap33Ok : PLift (checkCapRow 5 3 finiteCap33 finiteCap32 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap34 : CapFrame := eval% (capBack 5 2 finiteCap33)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap34Ok : PLift (checkCapRow 5 2 finiteCap34 finiteCap33 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap35 : CapFrame := eval% (capBack 5 1 finiteCap34)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap35Ok : PLift (checkCapRow 5 1 finiteCap35 finiteCap34 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap36 : CapFrame := eval% (capBack 5 0 finiteCap35)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap36Ok : PLift (checkCapRow 5 0 finiteCap36 finiteCap35 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap37 : CapFrame := eval% (capBack 5 11 finiteCap36)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap37Ok : PLift (checkCapRow 5 11 finiteCap37 finiteCap36 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap38 : CapFrame := eval% (capBack 5 10 finiteCap37)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap38Ok : PLift (checkCapRow 5 10 finiteCap38 finiteCap37 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap39 : CapFrame := eval% (capBack 5 9 finiteCap38)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap39Ok : PLift (checkCapRow 5 9 finiteCap39 finiteCap38 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap40 : CapFrame := eval% (capBack 5 8 finiteCap39)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap40Ok : PLift (checkCapRow 5 8 finiteCap40 finiteCap39 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap41 : CapFrame := eval% (capBack 5 7 finiteCap40)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap41Ok : PLift (checkCapRow 5 7 finiteCap41 finiteCap40 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap42 : CapFrame := eval% (capBack 5 6 finiteCap41)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap42Ok : PLift (checkCapRow 5 6 finiteCap42 finiteCap41 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap43 : CapFrame := eval% (capBack 5 5 finiteCap42)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap43Ok : PLift (checkCapRow 5 5 finiteCap43 finiteCap42 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap44 : CapFrame := eval% (capBack 5 4 finiteCap43)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap44Ok : PLift (checkCapRow 5 4 finiteCap44 finiteCap43 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap45 : CapFrame := eval% (capBack 5 3 finiteCap44)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap45Ok : PLift (checkCapRow 5 3 finiteCap45 finiteCap44 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap46 : CapFrame := eval% (capBack 5 2 finiteCap45)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap46Ok : PLift (checkCapRow 5 2 finiteCap46 finiteCap45 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap47 : CapFrame := eval% (capBack 5 1 finiteCap46)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap47Ok : PLift (checkCapRow 5 1 finiteCap47 finiteCap46 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap48 : CapFrame := eval% (capBack 5 0 finiteCap47)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap48Ok : PLift (checkCapRow 5 0 finiteCap48 finiteCap47 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap49 : CapFrame := eval% (capBack 5 11 finiteCap48)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap49Ok : PLift (checkCapRow 5 11 finiteCap49 finiteCap48 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap50 : CapFrame := eval% (capBack 5 10 finiteCap49)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap50Ok : PLift (checkCapRow 5 10 finiteCap50 finiteCap49 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap51 : CapFrame := eval% (capBack 5 9 finiteCap50)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap51Ok : PLift (checkCapRow 5 9 finiteCap51 finiteCap50 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap52 : CapFrame := eval% (capBack 5 8 finiteCap51)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap52Ok : PLift (checkCapRow 5 8 finiteCap52 finiteCap51 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap53 : CapFrame := eval% (capBack 5 7 finiteCap52)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap53Ok : PLift (checkCapRow 5 7 finiteCap53 finiteCap52 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap54 : CapFrame := eval% (capBack 5 6 finiteCap53)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap54Ok : PLift (checkCapRow 5 6 finiteCap54 finiteCap53 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap55 : CapFrame := eval% (capBack 5 5 finiteCap54)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap55Ok : PLift (checkCapRow 5 5 finiteCap55 finiteCap54 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap56 : CapFrame := eval% (capBack 5 4 finiteCap55)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap56Ok : PLift (checkCapRow 5 4 finiteCap56 finiteCap55 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap57 : CapFrame := eval% (capBack 5 3 finiteCap56)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap57Ok : PLift (checkCapRow 5 3 finiteCap57 finiteCap56 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap58 : CapFrame := eval% (capBack 5 2 finiteCap57)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap58Ok : PLift (checkCapRow 5 2 finiteCap58 finiteCap57 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap59 : CapFrame := eval% (capBack 5 1 finiteCap58)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap59Ok : PLift (checkCapRow 5 1 finiteCap59 finiteCap58 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap60 : CapFrame := eval% (capBack 5 0 finiteCap59)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap60Ok : PLift (checkCapRow 5 0 finiteCap60 finiteCap59 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap61 : CapFrame := eval% (capBack 5 11 finiteCap60)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap61Ok : PLift (checkCapRow 5 11 finiteCap61 finiteCap60 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap62 : CapFrame := eval% (capBack 5 10 finiteCap61)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap62Ok : PLift (checkCapRow 5 10 finiteCap62 finiteCap61 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap63 : CapFrame := eval% (capBack 5 9 finiteCap62)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap63Ok : PLift (checkCapRow 5 9 finiteCap63 finiteCap62 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap64 : CapFrame := eval% (capBack 5 8 finiteCap63)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap64Ok : PLift (checkCapRow 5 8 finiteCap64 finiteCap63 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap65 : CapFrame := eval% (capBack 5 7 finiteCap64)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap65Ok : PLift (checkCapRow 5 7 finiteCap65 finiteCap64 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap66 : CapFrame := eval% (capBack 5 6 finiteCap65)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap66Ok : PLift (checkCapRow 5 6 finiteCap66 finiteCap65 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap67 : CapFrame := eval% (capBack 5 5 finiteCap66)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap67Ok : PLift (checkCapRow 5 5 finiteCap67 finiteCap66 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap68 : CapFrame := eval% (capBack 5 4 finiteCap67)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap68Ok : PLift (checkCapRow 5 4 finiteCap68 finiteCap67 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap69 : CapFrame := eval% (capBack 5 3 finiteCap68)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap69Ok : PLift (checkCapRow 5 3 finiteCap69 finiteCap68 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap70 : CapFrame := eval% (capBack 5 2 finiteCap69)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap70Ok : PLift (checkCapRow 5 2 finiteCap70 finiteCap69 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap71 : CapFrame := eval% (capBack 5 1 finiteCap70)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap71Ok : PLift (checkCapRow 5 1 finiteCap71 finiteCap70 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap72 : CapFrame := eval% (capBack 5 0 finiteCap71)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap72Ok : PLift (checkCapRow 5 0 finiteCap72 finiteCap71 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap73 : CapFrame := eval% (capBack 5 11 finiteCap72)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap73Ok : PLift (checkCapRow 5 11 finiteCap73 finiteCap72 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap74 : CapFrame := eval% (capBack 5 10 finiteCap73)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap74Ok : PLift (checkCapRow 5 10 finiteCap74 finiteCap73 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap75 : CapFrame := eval% (capBack 5 9 finiteCap74)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap75Ok : PLift (checkCapRow 5 9 finiteCap75 finiteCap74 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap76 : CapFrame := eval% (capBack 5 8 finiteCap75)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap76Ok : PLift (checkCapRow 5 8 finiteCap76 finiteCap75 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap77 : CapFrame := eval% (capBack 5 7 finiteCap76)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap77Ok : PLift (checkCapRow 5 7 finiteCap77 finiteCap76 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap78 : CapFrame := eval% (capBack 5 6 finiteCap77)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap78Ok : PLift (checkCapRow 5 6 finiteCap78 finiteCap77 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap79 : CapFrame := eval% (capBack 5 5 finiteCap78)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap79Ok : PLift (checkCapRow 5 5 finiteCap79 finiteCap78 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap80 : CapFrame := eval% (capBack 5 4 finiteCap79)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap80Ok : PLift (checkCapRow 5 4 finiteCap80 finiteCap79 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap81 : CapFrame := eval% (capBack 5 3 finiteCap80)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap81Ok : PLift (checkCapRow 5 3 finiteCap81 finiteCap80 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap82 : CapFrame := eval% (capBack 5 2 finiteCap81)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap82Ok : PLift (checkCapRow 5 2 finiteCap82 finiteCap81 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap83 : CapFrame := eval% (capBack 5 1 finiteCap82)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap83Ok : PLift (checkCapRow 5 1 finiteCap83 finiteCap82 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap84 : CapFrame := eval% (capBack 5 0 finiteCap83)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap84Ok : PLift (checkCapRow 5 0 finiteCap84 finiteCap83 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap85 : CapFrame := eval% (capBack 5 11 finiteCap84)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap85Ok : PLift (checkCapRow 5 11 finiteCap85 finiteCap84 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap86 : CapFrame := eval% (capBack 5 10 finiteCap85)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap86Ok : PLift (checkCapRow 5 10 finiteCap86 finiteCap85 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap87 : CapFrame := eval% (capBack 5 9 finiteCap86)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap87Ok : PLift (checkCapRow 5 9 finiteCap87 finiteCap86 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap88 : CapFrame := eval% (capBack 5 8 finiteCap87)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap88Ok : PLift (checkCapRow 5 8 finiteCap88 finiteCap87 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap89 : CapFrame := eval% (capBack 5 7 finiteCap88)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap89Ok : PLift (checkCapRow 5 7 finiteCap89 finiteCap88 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap90 : CapFrame := eval% (capBack 5 6 finiteCap89)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap90Ok : PLift (checkCapRow 5 6 finiteCap90 finiteCap89 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap91 : CapFrame := eval% (capBack 5 5 finiteCap90)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap91Ok : PLift (checkCapRow 5 5 finiteCap91 finiteCap90 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap92 : CapFrame := eval% (capBack 5 4 finiteCap91)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap92Ok : PLift (checkCapRow 5 4 finiteCap92 finiteCap91 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap93 : CapFrame := eval% (capBack 5 3 finiteCap92)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap93Ok : PLift (checkCapRow 5 3 finiteCap93 finiteCap92 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap94 : CapFrame := eval% (capBack 5 2 finiteCap93)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap94Ok : PLift (checkCapRow 5 2 finiteCap94 finiteCap93 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap95 : CapFrame := eval% (capBack 5 1 finiteCap94)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap95Ok : PLift (checkCapRow 5 1 finiteCap95 finiteCap94 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap96 : CapFrame := eval% (capBack 5 0 finiteCap95)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap96Ok : PLift (checkCapRow 5 0 finiteCap96 finiteCap95 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap97 : CapFrame := eval% (capBack 5 11 finiteCap96)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap97Ok : PLift (checkCapRow 5 11 finiteCap97 finiteCap96 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap98 : CapFrame := eval% (capBack 5 10 finiteCap97)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap98Ok : PLift (checkCapRow 5 10 finiteCap98 finiteCap97 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap99 : CapFrame := eval% (capBack 5 9 finiteCap98)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap99Ok : PLift (checkCapRow 5 9 finiteCap99 finiteCap98 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap100 : CapFrame := eval% (capBack 5 8 finiteCap99)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap100Ok : PLift (checkCapRow 5 8 finiteCap100 finiteCap99 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap101 : CapFrame := eval% (capBack 5 7 finiteCap100)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap101Ok : PLift (checkCapRow 5 7 finiteCap101 finiteCap100 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap102 : CapFrame := eval% (capBack 5 6 finiteCap101)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap102Ok : PLift (checkCapRow 5 6 finiteCap102 finiteCap101 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap103 : CapFrame := eval% (capBack 5 5 finiteCap102)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap103Ok : PLift (checkCapRow 5 5 finiteCap103 finiteCap102 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap104 : CapFrame := eval% (capBack 5 4 finiteCap103)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap104Ok : PLift (checkCapRow 5 4 finiteCap104 finiteCap103 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap105 : CapFrame := eval% (capBack 5 3 finiteCap104)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap105Ok : PLift (checkCapRow 5 3 finiteCap105 finiteCap104 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap106 : CapFrame := eval% (capBack 5 2 finiteCap105)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap106Ok : PLift (checkCapRow 5 2 finiteCap106 finiteCap105 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap107 : CapFrame := eval% (capBack 5 1 finiteCap106)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap107Ok : PLift (checkCapRow 5 1 finiteCap107 finiteCap106 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap108 : CapFrame := eval% (capBack 5 0 finiteCap107)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap108Ok : PLift (checkCapRow 5 0 finiteCap108 finiteCap107 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap109 : CapFrame := eval% (capBack 5 11 finiteCap108)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap109Ok : PLift (checkCapRow 5 11 finiteCap109 finiteCap108 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap110 : CapFrame := eval% (capBack 5 10 finiteCap109)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap110Ok : PLift (checkCapRow 5 10 finiteCap110 finiteCap109 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap111 : CapFrame := eval% (capBack 5 9 finiteCap110)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap111Ok : PLift (checkCapRow 5 9 finiteCap111 finiteCap110 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap112 : CapFrame := eval% (capBack 5 8 finiteCap111)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap112Ok : PLift (checkCapRow 5 8 finiteCap112 finiteCap111 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap113 : CapFrame := eval% (capBack 5 7 finiteCap112)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap113Ok : PLift (checkCapRow 5 7 finiteCap113 finiteCap112 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap114 : CapFrame := eval% (capBack 5 6 finiteCap113)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap114Ok : PLift (checkCapRow 5 6 finiteCap114 finiteCap113 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap115 : CapFrame := eval% (capBack 5 5 finiteCap114)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap115Ok : PLift (checkCapRow 5 5 finiteCap115 finiteCap114 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap116 : CapFrame := eval% (capBack 5 4 finiteCap115)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap116Ok : PLift (checkCapRow 5 4 finiteCap116 finiteCap115 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap117 : CapFrame := eval% (capBack 5 3 finiteCap116)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap117Ok : PLift (checkCapRow 5 3 finiteCap117 finiteCap116 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap118 : CapFrame := eval% (capBack 5 2 finiteCap117)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap118Ok : PLift (checkCapRow 5 2 finiteCap118 finiteCap117 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap119 : CapFrame := eval% (capBack 5 1 finiteCap118)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap119Ok : PLift (checkCapRow 5 1 finiteCap119 finiteCap118 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap120 : CapFrame := eval% (capBack 5 0 finiteCap119)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap120Ok : PLift (checkCapRow 5 0 finiteCap120 finiteCap119 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap121 : CapFrame := eval% (capBack 5 11 finiteCap120)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap121Ok : PLift (checkCapRow 5 11 finiteCap121 finiteCap120 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap122 : CapFrame := eval% (capBack 5 10 finiteCap121)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap122Ok : PLift (checkCapRow 5 10 finiteCap122 finiteCap121 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap123 : CapFrame := eval% (capBack 5 9 finiteCap122)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap123Ok : PLift (checkCapRow 5 9 finiteCap123 finiteCap122 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap124 : CapFrame := eval% (capBack 5 8 finiteCap123)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap124Ok : PLift (checkCapRow 5 8 finiteCap124 finiteCap123 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap125 : CapFrame := eval% (capBack 5 7 finiteCap124)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap125Ok : PLift (checkCapRow 5 7 finiteCap125 finiteCap124 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap126 : CapFrame := eval% (capBack 5 6 finiteCap125)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap126Ok : PLift (checkCapRow 5 6 finiteCap126 finiteCap125 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap127 : CapFrame := eval% (capBack 5 5 finiteCap126)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap127Ok : PLift (checkCapRow 5 5 finiteCap127 finiteCap126 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap128 : CapFrame := eval% (capBack 5 4 finiteCap127)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap128Ok : PLift (checkCapRow 5 4 finiteCap128 finiteCap127 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap129 : CapFrame := eval% (capBack 5 3 finiteCap128)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap129Ok : PLift (checkCapRow 5 3 finiteCap129 finiteCap128 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap130 : CapFrame := eval% (capBack 5 2 finiteCap129)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap130Ok : PLift (checkCapRow 5 2 finiteCap130 finiteCap129 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap131 : CapFrame := eval% (capBack 5 1 finiteCap130)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap131Ok : PLift (checkCapRow 5 1 finiteCap131 finiteCap130 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap132 : CapFrame := eval% (capBack 5 0 finiteCap131)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap132Ok : PLift (checkCapRow 5 0 finiteCap132 finiteCap131 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap133 : CapFrame := eval% (capBack 5 11 finiteCap132)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap133Ok : PLift (checkCapRow 5 11 finiteCap133 finiteCap132 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap134 : CapFrame := eval% (capBack 5 10 finiteCap133)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap134Ok : PLift (checkCapRow 5 10 finiteCap134 finiteCap133 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap135 : CapFrame := eval% (capBack 5 9 finiteCap134)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap135Ok : PLift (checkCapRow 5 9 finiteCap135 finiteCap134 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap136 : CapFrame := eval% (capBack 5 8 finiteCap135)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap136Ok : PLift (checkCapRow 5 8 finiteCap136 finiteCap135 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap137 : CapFrame := eval% (capBack 5 7 finiteCap136)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap137Ok : PLift (checkCapRow 5 7 finiteCap137 finiteCap136 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap138 : CapFrame := eval% (capBack 5 6 finiteCap137)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap138Ok : PLift (checkCapRow 5 6 finiteCap138 finiteCap137 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap139 : CapFrame := eval% (capBack 5 5 finiteCap138)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap139Ok : PLift (checkCapRow 5 5 finiteCap139 finiteCap138 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap140 : CapFrame := eval% (capBack 5 4 finiteCap139)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap140Ok : PLift (checkCapRow 5 4 finiteCap140 finiteCap139 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap141 : CapFrame := eval% (capBack 5 3 finiteCap140)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap141Ok : PLift (checkCapRow 5 3 finiteCap141 finiteCap140 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap142 : CapFrame := eval% (capBack 5 2 finiteCap141)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap142Ok : PLift (checkCapRow 5 2 finiteCap142 finiteCap141 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap143 : CapFrame := eval% (capBack 5 1 finiteCap142)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap143Ok : PLift (checkCapRow 5 1 finiteCap143 finiteCap142 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def finiteCap144 : CapFrame := eval% (capBack 5 0 finiteCap143)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteCap144Ok : PLift (checkCapRow 5 0 finiteCap144 finiteCap143 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteStart1 : PLift (packedScore finiteCap12.1 0 = 9) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteStart2 : PLift (packedScore finiteCap24.1 0 = 5) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteStart3 : PLift (packedScore finiteCap36.1 0 = 12) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteStart4 : PLift (packedScore finiteCap48.1 0 = 8) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteStart5 : PLift (packedScore finiteCap60.1 0 = 5) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteStart6 : PLift (packedScore finiteCap72.1 0 = 6) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteStart7 : PLift (packedScore finiteCap84.1 0 = 8) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteStart8 : PLift (packedScore finiteCap96.1 0 = 6) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteStart9 : PLift (packedScore finiteCap108.1 0 = 7) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteStart10 : PLift (packedScore finiteCap120.1 0 = 8) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteStart11 : PLift (packedScore finiteCap132.1 0 = 11) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def finiteStart12 : PLift (packedScore finiteCap144.1 0 = 10) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseSeeds : PhaseSeeds := eval% seedPhases

def phaseCap0_0 : CapFrame := phaseSeeds.1

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseStart0 : PLift (packedScore phaseCap0_0.1 0 = 8) := ⟨by decide +kernel⟩

def phaseCap1_0 : CapFrame := phaseSeeds.2.1

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseStart1 : PLift (packedScore phaseCap1_0.1 0 = 8) := ⟨by decide +kernel⟩

def phaseCap2_0 : CapFrame := phaseSeeds.2.2.1

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseStart2 : PLift (packedScore phaseCap2_0.1 0 = 8) := ⟨by decide +kernel⟩

def phaseCap3_0 : CapFrame := phaseSeeds.2.2.2.1

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseStart3 : PLift (packedScore phaseCap3_0.1 0 = 12) := ⟨by decide +kernel⟩

def phaseCap4_0 : CapFrame := phaseSeeds.2.2.2.2.1

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseStart4 : PLift (packedScore phaseCap4_0.1 0 = 8) := ⟨by decide +kernel⟩

def phaseCap5_0 : CapFrame := phaseSeeds.2.2.2.2.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseStart5 : PLift (packedScore phaseCap5_0.1 0 = 9) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap0_11 : CapFrame := eval% (capBack 7 11 phaseCap5_0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap0_11Ok : PLift (checkCapRow 7 11 phaseCap0_11 phaseCap5_0 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap0_10 : CapFrame := eval% (capBack 7 10 phaseCap0_11)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap0_10Ok : PLift (checkCapRow 7 10 phaseCap0_10 phaseCap0_11 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap0_9 : CapFrame := eval% (capBack 7 9 phaseCap0_10)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap0_9Ok : PLift (checkCapRow 7 9 phaseCap0_9 phaseCap0_10 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap0_8 : CapFrame := eval% (capBack 7 8 phaseCap0_9)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap0_8Ok : PLift (checkCapRow 7 8 phaseCap0_8 phaseCap0_9 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap0_7 : CapFrame := eval% (capBack 7 7 phaseCap0_8)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap0_7Ok : PLift (checkCapRow 7 7 phaseCap0_7 phaseCap0_8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap0_6 : CapFrame := eval% (capBack 7 6 phaseCap0_7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap0_6Ok : PLift (checkCapRow 7 6 phaseCap0_6 phaseCap0_7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap0_5 : CapFrame := eval% (capBack 7 5 phaseCap0_6)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap0_5Ok : PLift (checkCapRow 7 5 phaseCap0_5 phaseCap0_6 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap0_4 : CapFrame := eval% (capBack 7 4 phaseCap0_5)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap0_4Ok : PLift (checkCapRow 7 4 phaseCap0_4 phaseCap0_5 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap0_3 : CapFrame := eval% (capBack 7 3 phaseCap0_4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap0_3Ok : PLift (checkCapRow 7 3 phaseCap0_3 phaseCap0_4 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap0_2 : CapFrame := eval% (capBack 7 2 phaseCap0_3)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap0_2Ok : PLift (checkCapRow 7 2 phaseCap0_2 phaseCap0_3 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap0_1 : CapFrame := eval% (capBack 7 1 phaseCap0_2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap0_1Ok : PLift (checkCapRow 7 1 phaseCap0_1 phaseCap0_2 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap0_0Ok : PLift (checkCapRow 7 0 phaseCap0_0 phaseCap0_1 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap1_11 : CapFrame := eval% (capBack 7 11 phaseCap0_0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap1_11Ok : PLift (checkCapRow 7 11 phaseCap1_11 phaseCap0_0 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap1_10 : CapFrame := eval% (capBack 7 10 phaseCap1_11)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap1_10Ok : PLift (checkCapRow 7 10 phaseCap1_10 phaseCap1_11 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap1_9 : CapFrame := eval% (capBack 7 9 phaseCap1_10)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap1_9Ok : PLift (checkCapRow 7 9 phaseCap1_9 phaseCap1_10 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap1_8 : CapFrame := eval% (capBack 7 8 phaseCap1_9)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap1_8Ok : PLift (checkCapRow 7 8 phaseCap1_8 phaseCap1_9 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap1_7 : CapFrame := eval% (capBack 7 7 phaseCap1_8)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap1_7Ok : PLift (checkCapRow 7 7 phaseCap1_7 phaseCap1_8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap1_6 : CapFrame := eval% (capBack 7 6 phaseCap1_7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap1_6Ok : PLift (checkCapRow 7 6 phaseCap1_6 phaseCap1_7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap1_5 : CapFrame := eval% (capBack 7 5 phaseCap1_6)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap1_5Ok : PLift (checkCapRow 7 5 phaseCap1_5 phaseCap1_6 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap1_4 : CapFrame := eval% (capBack 7 4 phaseCap1_5)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap1_4Ok : PLift (checkCapRow 7 4 phaseCap1_4 phaseCap1_5 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap1_3 : CapFrame := eval% (capBack 7 3 phaseCap1_4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap1_3Ok : PLift (checkCapRow 7 3 phaseCap1_3 phaseCap1_4 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap1_2 : CapFrame := eval% (capBack 7 2 phaseCap1_3)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap1_2Ok : PLift (checkCapRow 7 2 phaseCap1_2 phaseCap1_3 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap1_1 : CapFrame := eval% (capBack 7 1 phaseCap1_2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap1_1Ok : PLift (checkCapRow 7 1 phaseCap1_1 phaseCap1_2 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap1_0Ok : PLift (checkCapRow 7 0 phaseCap1_0 phaseCap1_1 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap2_11 : CapFrame := eval% (capBack 7 11 phaseCap1_0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap2_11Ok : PLift (checkCapRow 7 11 phaseCap2_11 phaseCap1_0 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap2_10 : CapFrame := eval% (capBack 7 10 phaseCap2_11)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap2_10Ok : PLift (checkCapRow 7 10 phaseCap2_10 phaseCap2_11 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap2_9 : CapFrame := eval% (capBack 7 9 phaseCap2_10)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap2_9Ok : PLift (checkCapRow 7 9 phaseCap2_9 phaseCap2_10 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap2_8 : CapFrame := eval% (capBack 7 8 phaseCap2_9)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap2_8Ok : PLift (checkCapRow 7 8 phaseCap2_8 phaseCap2_9 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap2_7 : CapFrame := eval% (capBack 7 7 phaseCap2_8)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap2_7Ok : PLift (checkCapRow 7 7 phaseCap2_7 phaseCap2_8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap2_6 : CapFrame := eval% (capBack 7 6 phaseCap2_7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap2_6Ok : PLift (checkCapRow 7 6 phaseCap2_6 phaseCap2_7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap2_5 : CapFrame := eval% (capBack 7 5 phaseCap2_6)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap2_5Ok : PLift (checkCapRow 7 5 phaseCap2_5 phaseCap2_6 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap2_4 : CapFrame := eval% (capBack 7 4 phaseCap2_5)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap2_4Ok : PLift (checkCapRow 7 4 phaseCap2_4 phaseCap2_5 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap2_3 : CapFrame := eval% (capBack 7 3 phaseCap2_4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap2_3Ok : PLift (checkCapRow 7 3 phaseCap2_3 phaseCap2_4 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap2_2 : CapFrame := eval% (capBack 7 2 phaseCap2_3)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap2_2Ok : PLift (checkCapRow 7 2 phaseCap2_2 phaseCap2_3 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap2_1 : CapFrame := eval% (capBack 7 1 phaseCap2_2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap2_1Ok : PLift (checkCapRow 7 1 phaseCap2_1 phaseCap2_2 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap2_0Ok : PLift (checkCapRow 7 0 phaseCap2_0 phaseCap2_1 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap3_11 : CapFrame := eval% (capBack 7 11 phaseCap2_0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap3_11Ok : PLift (checkCapRow 7 11 phaseCap3_11 phaseCap2_0 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap3_10 : CapFrame := eval% (capBack 7 10 phaseCap3_11)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap3_10Ok : PLift (checkCapRow 7 10 phaseCap3_10 phaseCap3_11 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap3_9 : CapFrame := eval% (capBack 7 9 phaseCap3_10)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap3_9Ok : PLift (checkCapRow 7 9 phaseCap3_9 phaseCap3_10 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap3_8 : CapFrame := eval% (capBack 7 8 phaseCap3_9)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap3_8Ok : PLift (checkCapRow 7 8 phaseCap3_8 phaseCap3_9 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap3_7 : CapFrame := eval% (capBack 7 7 phaseCap3_8)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap3_7Ok : PLift (checkCapRow 7 7 phaseCap3_7 phaseCap3_8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap3_6 : CapFrame := eval% (capBack 7 6 phaseCap3_7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap3_6Ok : PLift (checkCapRow 7 6 phaseCap3_6 phaseCap3_7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap3_5 : CapFrame := eval% (capBack 7 5 phaseCap3_6)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap3_5Ok : PLift (checkCapRow 7 5 phaseCap3_5 phaseCap3_6 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap3_4 : CapFrame := eval% (capBack 7 4 phaseCap3_5)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap3_4Ok : PLift (checkCapRow 7 4 phaseCap3_4 phaseCap3_5 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap3_3 : CapFrame := eval% (capBack 7 3 phaseCap3_4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap3_3Ok : PLift (checkCapRow 7 3 phaseCap3_3 phaseCap3_4 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap3_2 : CapFrame := eval% (capBack 7 2 phaseCap3_3)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap3_2Ok : PLift (checkCapRow 7 2 phaseCap3_2 phaseCap3_3 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap3_1 : CapFrame := eval% (capBack 7 1 phaseCap3_2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap3_1Ok : PLift (checkCapRow 7 1 phaseCap3_1 phaseCap3_2 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap3_0Ok : PLift (checkCapRow 7 0 phaseCap3_0 phaseCap3_1 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap4_11 : CapFrame := eval% (capBack 7 11 phaseCap3_0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap4_11Ok : PLift (checkCapRow 7 11 phaseCap4_11 phaseCap3_0 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap4_10 : CapFrame := eval% (capBack 7 10 phaseCap4_11)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap4_10Ok : PLift (checkCapRow 7 10 phaseCap4_10 phaseCap4_11 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap4_9 : CapFrame := eval% (capBack 7 9 phaseCap4_10)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap4_9Ok : PLift (checkCapRow 7 9 phaseCap4_9 phaseCap4_10 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap4_8 : CapFrame := eval% (capBack 7 8 phaseCap4_9)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap4_8Ok : PLift (checkCapRow 7 8 phaseCap4_8 phaseCap4_9 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap4_7 : CapFrame := eval% (capBack 7 7 phaseCap4_8)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap4_7Ok : PLift (checkCapRow 7 7 phaseCap4_7 phaseCap4_8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap4_6 : CapFrame := eval% (capBack 7 6 phaseCap4_7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap4_6Ok : PLift (checkCapRow 7 6 phaseCap4_6 phaseCap4_7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap4_5 : CapFrame := eval% (capBack 7 5 phaseCap4_6)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap4_5Ok : PLift (checkCapRow 7 5 phaseCap4_5 phaseCap4_6 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap4_4 : CapFrame := eval% (capBack 7 4 phaseCap4_5)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap4_4Ok : PLift (checkCapRow 7 4 phaseCap4_4 phaseCap4_5 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap4_3 : CapFrame := eval% (capBack 7 3 phaseCap4_4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap4_3Ok : PLift (checkCapRow 7 3 phaseCap4_3 phaseCap4_4 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap4_2 : CapFrame := eval% (capBack 7 2 phaseCap4_3)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap4_2Ok : PLift (checkCapRow 7 2 phaseCap4_2 phaseCap4_3 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap4_1 : CapFrame := eval% (capBack 7 1 phaseCap4_2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap4_1Ok : PLift (checkCapRow 7 1 phaseCap4_1 phaseCap4_2 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap4_0Ok : PLift (checkCapRow 7 0 phaseCap4_0 phaseCap4_1 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap5_11 : CapFrame := eval% (capBack 7 11 phaseCap4_0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap5_11Ok : PLift (checkCapRow 7 11 phaseCap5_11 phaseCap4_0 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap5_10 : CapFrame := eval% (capBack 7 10 phaseCap5_11)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap5_10Ok : PLift (checkCapRow 7 10 phaseCap5_10 phaseCap5_11 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap5_9 : CapFrame := eval% (capBack 7 9 phaseCap5_10)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap5_9Ok : PLift (checkCapRow 7 9 phaseCap5_9 phaseCap5_10 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap5_8 : CapFrame := eval% (capBack 7 8 phaseCap5_9)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap5_8Ok : PLift (checkCapRow 7 8 phaseCap5_8 phaseCap5_9 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap5_7 : CapFrame := eval% (capBack 7 7 phaseCap5_8)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap5_7Ok : PLift (checkCapRow 7 7 phaseCap5_7 phaseCap5_8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap5_6 : CapFrame := eval% (capBack 7 6 phaseCap5_7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap5_6Ok : PLift (checkCapRow 7 6 phaseCap5_6 phaseCap5_7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap5_5 : CapFrame := eval% (capBack 7 5 phaseCap5_6)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap5_5Ok : PLift (checkCapRow 7 5 phaseCap5_5 phaseCap5_6 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap5_4 : CapFrame := eval% (capBack 7 4 phaseCap5_5)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap5_4Ok : PLift (checkCapRow 7 4 phaseCap5_4 phaseCap5_5 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap5_3 : CapFrame := eval% (capBack 7 3 phaseCap5_4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap5_3Ok : PLift (checkCapRow 7 3 phaseCap5_3 phaseCap5_4 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap5_2 : CapFrame := eval% (capBack 7 2 phaseCap5_3)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap5_2Ok : PLift (checkCapRow 7 2 phaseCap5_2 phaseCap5_3 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def phaseCap5_1 : CapFrame := eval% (capBack 7 1 phaseCap5_2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap5_1Ok : PLift (checkCapRow 7 1 phaseCap5_1 phaseCap5_2 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseCap5_0Ok : PLift (checkCapRow 7 0 phaseCap5_0 phaseCap5_1 = true) := ⟨by decide +kernel⟩

def mandatoryCap0 : CapFrame := phaseCap5_0

set_option maxRecDepth 4096 in
def mandatoryCap1 : CapFrame := eval% (capBack 7 11 mandatoryCap0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap1Ok : PLift (checkCapRow 7 11 mandatoryCap1 mandatoryCap0 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap2 : CapFrame := eval% (capBack 7 10 mandatoryCap1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap2Ok : PLift (checkCapRow 7 10 mandatoryCap2 mandatoryCap1 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap3 : CapFrame := eval% (capBack 7 9 mandatoryCap2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap3Ok : PLift (checkCapRow 7 9 mandatoryCap3 mandatoryCap2 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap4 : CapFrame := eval% (capBack 7 8 mandatoryCap3)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap4Ok : PLift (checkCapRow 7 8 mandatoryCap4 mandatoryCap3 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap5 : CapFrame := eval% (capBack 7 7 mandatoryCap4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap5Ok : PLift (checkCapRow 7 7 mandatoryCap5 mandatoryCap4 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap6 : CapFrame := eval% (capBack 7 6 mandatoryCap5)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap6Ok : PLift (checkCapRow 7 6 mandatoryCap6 mandatoryCap5 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap7 : CapFrame := eval% (capBack 7 5 mandatoryCap6)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap7Ok : PLift (checkCapRow 7 5 mandatoryCap7 mandatoryCap6 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap8 : CapFrame := eval% (capBack 7 4 mandatoryCap7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap8Ok : PLift (checkCapRow 7 4 mandatoryCap8 mandatoryCap7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap9 : CapFrame := eval% (capBack 7 3 mandatoryCap8)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap9Ok : PLift (checkCapRow 7 3 mandatoryCap9 mandatoryCap8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap10 : CapFrame := eval% (capBack 7 2 mandatoryCap9)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap10Ok : PLift (checkCapRow 7 2 mandatoryCap10 mandatoryCap9 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap11 : CapFrame := eval% (capBack 7 1 mandatoryCap10)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap11Ok : PLift (checkCapRow 7 1 mandatoryCap11 mandatoryCap10 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap12 : CapFrame := eval% (capBack 7 0 mandatoryCap11)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap12Ok : PLift (checkCapRow 7 0 mandatoryCap12 mandatoryCap11 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap13 : CapFrame := eval% (capBack 7 11 mandatoryCap12)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap13Ok : PLift (checkCapRow 7 11 mandatoryCap13 mandatoryCap12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap14 : CapFrame := eval% (capBack 7 10 mandatoryCap13)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap14Ok : PLift (checkCapRow 7 10 mandatoryCap14 mandatoryCap13 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap15 : CapFrame := eval% (capBack 7 9 mandatoryCap14)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap15Ok : PLift (checkCapRow 7 9 mandatoryCap15 mandatoryCap14 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap16 : CapFrame := eval% (capBack 7 8 mandatoryCap15)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap16Ok : PLift (checkCapRow 7 8 mandatoryCap16 mandatoryCap15 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap17 : CapFrame := eval% (capBack 7 7 mandatoryCap16)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap17Ok : PLift (checkCapRow 7 7 mandatoryCap17 mandatoryCap16 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap18 : CapFrame := eval% (capBack 7 6 mandatoryCap17)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap18Ok : PLift (checkCapRow 7 6 mandatoryCap18 mandatoryCap17 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap19 : CapFrame := eval% (capBack 7 5 mandatoryCap18)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap19Ok : PLift (checkCapRow 7 5 mandatoryCap19 mandatoryCap18 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap20 : CapFrame := eval% (capBack 7 4 mandatoryCap19)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap20Ok : PLift (checkCapRow 7 4 mandatoryCap20 mandatoryCap19 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap21 : CapFrame := eval% (capBack 7 3 mandatoryCap20)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap21Ok : PLift (checkCapRow 7 3 mandatoryCap21 mandatoryCap20 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap22 : CapFrame := eval% (capBack 7 2 mandatoryCap21)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap22Ok : PLift (checkCapRow 7 2 mandatoryCap22 mandatoryCap21 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap23 : CapFrame := eval% (capBack 7 1 mandatoryCap22)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap23Ok : PLift (checkCapRow 7 1 mandatoryCap23 mandatoryCap22 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap24 : CapFrame := eval% (capBack 7 0 mandatoryCap23)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap24Ok : PLift (checkCapRow 7 0 mandatoryCap24 mandatoryCap23 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap25 : CapFrame := eval% (capBack 7 11 mandatoryCap24)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap25Ok : PLift (checkCapRow 7 11 mandatoryCap25 mandatoryCap24 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap26 : CapFrame := eval% (capBack 7 10 mandatoryCap25)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap26Ok : PLift (checkCapRow 7 10 mandatoryCap26 mandatoryCap25 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap27 : CapFrame := eval% (capBack 7 9 mandatoryCap26)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap27Ok : PLift (checkCapRow 7 9 mandatoryCap27 mandatoryCap26 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap28 : CapFrame := eval% (capBack 7 8 mandatoryCap27)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap28Ok : PLift (checkCapRow 7 8 mandatoryCap28 mandatoryCap27 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap29 : CapFrame := eval% (capBack 7 7 mandatoryCap28)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap29Ok : PLift (checkCapRow 7 7 mandatoryCap29 mandatoryCap28 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap30 : CapFrame := eval% (capBack 7 6 mandatoryCap29)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap30Ok : PLift (checkCapRow 7 6 mandatoryCap30 mandatoryCap29 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap31 : CapFrame := eval% (capBack 7 5 mandatoryCap30)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap31Ok : PLift (checkCapRow 7 5 mandatoryCap31 mandatoryCap30 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap32 : CapFrame := eval% (capBack 7 4 mandatoryCap31)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap32Ok : PLift (checkCapRow 7 4 mandatoryCap32 mandatoryCap31 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap33 : CapFrame := eval% (capBack 7 3 mandatoryCap32)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap33Ok : PLift (checkCapRow 7 3 mandatoryCap33 mandatoryCap32 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap34 : CapFrame := eval% (capBack 7 2 mandatoryCap33)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap34Ok : PLift (checkCapRow 7 2 mandatoryCap34 mandatoryCap33 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap35 : CapFrame := eval% (capBack 7 1 mandatoryCap34)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap35Ok : PLift (checkCapRow 7 1 mandatoryCap35 mandatoryCap34 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap36 : CapFrame := eval% (capBack 7 0 mandatoryCap35)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap36Ok : PLift (checkCapRow 7 0 mandatoryCap36 mandatoryCap35 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap37 : CapFrame := eval% (capBack 7 11 mandatoryCap36)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap37Ok : PLift (checkCapRow 7 11 mandatoryCap37 mandatoryCap36 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap38 : CapFrame := eval% (capBack 7 10 mandatoryCap37)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap38Ok : PLift (checkCapRow 7 10 mandatoryCap38 mandatoryCap37 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap39 : CapFrame := eval% (capBack 7 9 mandatoryCap38)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap39Ok : PLift (checkCapRow 7 9 mandatoryCap39 mandatoryCap38 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap40 : CapFrame := eval% (capBack 7 8 mandatoryCap39)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap40Ok : PLift (checkCapRow 7 8 mandatoryCap40 mandatoryCap39 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap41 : CapFrame := eval% (capBack 7 7 mandatoryCap40)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap41Ok : PLift (checkCapRow 7 7 mandatoryCap41 mandatoryCap40 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap42 : CapFrame := eval% (capBack 7 6 mandatoryCap41)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap42Ok : PLift (checkCapRow 7 6 mandatoryCap42 mandatoryCap41 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap43 : CapFrame := eval% (capBack 7 5 mandatoryCap42)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap43Ok : PLift (checkCapRow 7 5 mandatoryCap43 mandatoryCap42 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap44 : CapFrame := eval% (capBack 7 4 mandatoryCap43)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap44Ok : PLift (checkCapRow 7 4 mandatoryCap44 mandatoryCap43 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap45 : CapFrame := eval% (capBack 7 3 mandatoryCap44)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap45Ok : PLift (checkCapRow 7 3 mandatoryCap45 mandatoryCap44 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap46 : CapFrame := eval% (capBack 7 2 mandatoryCap45)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap46Ok : PLift (checkCapRow 7 2 mandatoryCap46 mandatoryCap45 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap47 : CapFrame := eval% (capBack 7 1 mandatoryCap46)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap47Ok : PLift (checkCapRow 7 1 mandatoryCap47 mandatoryCap46 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def mandatoryCap48 : CapFrame := eval% (capBack 7 0 mandatoryCap47)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryCap48Ok : PLift (checkCapRow 7 0 mandatoryCap48 mandatoryCap47 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def mandatoryStart : PLift (packedScore mandatoryCap48.1 0 = 8) := ⟨by decide +kernel⟩

def finiteCapAt (k : ℕ) : CapFrame := (if k < 72 then (if k < 36 then (if k < 18 then (if k < 9 then (if k < 4 then (if k < 2 then (if k < 1 then finiteCap0 else finiteCap1) else (if k < 3 then finiteCap2 else finiteCap3)) else (if k < 6 then (if k < 5 then finiteCap4 else finiteCap5) else (if k < 7 then finiteCap6 else (if k < 8 then finiteCap7 else finiteCap8)))) else (if k < 13 then (if k < 11 then (if k < 10 then finiteCap9 else finiteCap10) else (if k < 12 then finiteCap11 else finiteCap12)) else (if k < 15 then (if k < 14 then finiteCap13 else finiteCap14) else (if k < 16 then finiteCap15 else (if k < 17 then finiteCap16 else finiteCap17))))) else (if k < 27 then (if k < 22 then (if k < 20 then (if k < 19 then finiteCap18 else finiteCap19) else (if k < 21 then finiteCap20 else finiteCap21)) else (if k < 24 then (if k < 23 then finiteCap22 else finiteCap23) else (if k < 25 then finiteCap24 else (if k < 26 then finiteCap25 else finiteCap26)))) else (if k < 31 then (if k < 29 then (if k < 28 then finiteCap27 else finiteCap28) else (if k < 30 then finiteCap29 else finiteCap30)) else (if k < 33 then (if k < 32 then finiteCap31 else finiteCap32) else (if k < 34 then finiteCap33 else (if k < 35 then finiteCap34 else finiteCap35)))))) else (if k < 54 then (if k < 45 then (if k < 40 then (if k < 38 then (if k < 37 then finiteCap36 else finiteCap37) else (if k < 39 then finiteCap38 else finiteCap39)) else (if k < 42 then (if k < 41 then finiteCap40 else finiteCap41) else (if k < 43 then finiteCap42 else (if k < 44 then finiteCap43 else finiteCap44)))) else (if k < 49 then (if k < 47 then (if k < 46 then finiteCap45 else finiteCap46) else (if k < 48 then finiteCap47 else finiteCap48)) else (if k < 51 then (if k < 50 then finiteCap49 else finiteCap50) else (if k < 52 then finiteCap51 else (if k < 53 then finiteCap52 else finiteCap53))))) else (if k < 63 then (if k < 58 then (if k < 56 then (if k < 55 then finiteCap54 else finiteCap55) else (if k < 57 then finiteCap56 else finiteCap57)) else (if k < 60 then (if k < 59 then finiteCap58 else finiteCap59) else (if k < 61 then finiteCap60 else (if k < 62 then finiteCap61 else finiteCap62)))) else (if k < 67 then (if k < 65 then (if k < 64 then finiteCap63 else finiteCap64) else (if k < 66 then finiteCap65 else finiteCap66)) else (if k < 69 then (if k < 68 then finiteCap67 else finiteCap68) else (if k < 70 then finiteCap69 else (if k < 71 then finiteCap70 else finiteCap71))))))) else (if k < 108 then (if k < 90 then (if k < 81 then (if k < 76 then (if k < 74 then (if k < 73 then finiteCap72 else finiteCap73) else (if k < 75 then finiteCap74 else finiteCap75)) else (if k < 78 then (if k < 77 then finiteCap76 else finiteCap77) else (if k < 79 then finiteCap78 else (if k < 80 then finiteCap79 else finiteCap80)))) else (if k < 85 then (if k < 83 then (if k < 82 then finiteCap81 else finiteCap82) else (if k < 84 then finiteCap83 else finiteCap84)) else (if k < 87 then (if k < 86 then finiteCap85 else finiteCap86) else (if k < 88 then finiteCap87 else (if k < 89 then finiteCap88 else finiteCap89))))) else (if k < 99 then (if k < 94 then (if k < 92 then (if k < 91 then finiteCap90 else finiteCap91) else (if k < 93 then finiteCap92 else finiteCap93)) else (if k < 96 then (if k < 95 then finiteCap94 else finiteCap95) else (if k < 97 then finiteCap96 else (if k < 98 then finiteCap97 else finiteCap98)))) else (if k < 103 then (if k < 101 then (if k < 100 then finiteCap99 else finiteCap100) else (if k < 102 then finiteCap101 else finiteCap102)) else (if k < 105 then (if k < 104 then finiteCap103 else finiteCap104) else (if k < 106 then finiteCap105 else (if k < 107 then finiteCap106 else finiteCap107)))))) else (if k < 126 then (if k < 117 then (if k < 112 then (if k < 110 then (if k < 109 then finiteCap108 else finiteCap109) else (if k < 111 then finiteCap110 else finiteCap111)) else (if k < 114 then (if k < 113 then finiteCap112 else finiteCap113) else (if k < 115 then finiteCap114 else (if k < 116 then finiteCap115 else finiteCap116)))) else (if k < 121 then (if k < 119 then (if k < 118 then finiteCap117 else finiteCap118) else (if k < 120 then finiteCap119 else finiteCap120)) else (if k < 123 then (if k < 122 then finiteCap121 else finiteCap122) else (if k < 124 then finiteCap123 else (if k < 125 then finiteCap124 else finiteCap125))))) else (if k < 135 then (if k < 130 then (if k < 128 then (if k < 127 then finiteCap126 else finiteCap127) else (if k < 129 then finiteCap128 else finiteCap129)) else (if k < 132 then (if k < 131 then finiteCap130 else finiteCap131) else (if k < 133 then finiteCap132 else (if k < 134 then finiteCap133 else finiteCap134)))) else (if k < 140 then (if k < 137 then (if k < 136 then finiteCap135 else finiteCap136) else (if k < 138 then finiteCap137 else (if k < 139 then finiteCap138 else finiteCap139))) else (if k < 142 then (if k < 141 then finiteCap140 else finiteCap141) else (if k < 143 then finiteCap142 else (if k < 144 then finiteCap143 else finiteCap144))))))))

theorem finiteCapAt_step (k : ℕ) (hk : k < 144) :
    checkCapRow 5 (Fin.ofNat 12 (144-1-k)) (finiteCapAt (k+1)) (finiteCapAt k) = true := by
  by_cases hsplit72 : k < 72
  · by_cases hsplit36 : k < 36
    · by_cases hsplit18 : k < 18
      · by_cases hsplit9 : k < 9
        · by_cases hsplit4 : k < 4
          · by_cases hsplit2 : k < 2
            · by_cases hsplit1 : k < 1
              · have hq : k = 0 := by omega
                subst k
                exact finiteCap1Ok.down
              · have hq : k = 1 := by omega
                subst k
                exact finiteCap2Ok.down
            · by_cases hsplit3 : k < 3
              · have hq : k = 2 := by omega
                subst k
                exact finiteCap3Ok.down
              · have hq : k = 3 := by omega
                subst k
                exact finiteCap4Ok.down
          · by_cases hsplit6 : k < 6
            · by_cases hsplit5 : k < 5
              · have hq : k = 4 := by omega
                subst k
                exact finiteCap5Ok.down
              · have hq : k = 5 := by omega
                subst k
                exact finiteCap6Ok.down
            · by_cases hsplit7 : k < 7
              · have hq : k = 6 := by omega
                subst k
                exact finiteCap7Ok.down
              · by_cases hsplit8 : k < 8
                · have hq : k = 7 := by omega
                  subst k
                  exact finiteCap8Ok.down
                · have hq : k = 8 := by omega
                  subst k
                  exact finiteCap9Ok.down
        · by_cases hsplit13 : k < 13
          · by_cases hsplit11 : k < 11
            · by_cases hsplit10 : k < 10
              · have hq : k = 9 := by omega
                subst k
                exact finiteCap10Ok.down
              · have hq : k = 10 := by omega
                subst k
                exact finiteCap11Ok.down
            · by_cases hsplit12 : k < 12
              · have hq : k = 11 := by omega
                subst k
                exact finiteCap12Ok.down
              · have hq : k = 12 := by omega
                subst k
                exact finiteCap13Ok.down
          · by_cases hsplit15 : k < 15
            · by_cases hsplit14 : k < 14
              · have hq : k = 13 := by omega
                subst k
                exact finiteCap14Ok.down
              · have hq : k = 14 := by omega
                subst k
                exact finiteCap15Ok.down
            · by_cases hsplit16 : k < 16
              · have hq : k = 15 := by omega
                subst k
                exact finiteCap16Ok.down
              · by_cases hsplit17 : k < 17
                · have hq : k = 16 := by omega
                  subst k
                  exact finiteCap17Ok.down
                · have hq : k = 17 := by omega
                  subst k
                  exact finiteCap18Ok.down
      · by_cases hsplit27 : k < 27
        · by_cases hsplit22 : k < 22
          · by_cases hsplit20 : k < 20
            · by_cases hsplit19 : k < 19
              · have hq : k = 18 := by omega
                subst k
                exact finiteCap19Ok.down
              · have hq : k = 19 := by omega
                subst k
                exact finiteCap20Ok.down
            · by_cases hsplit21 : k < 21
              · have hq : k = 20 := by omega
                subst k
                exact finiteCap21Ok.down
              · have hq : k = 21 := by omega
                subst k
                exact finiteCap22Ok.down
          · by_cases hsplit24 : k < 24
            · by_cases hsplit23 : k < 23
              · have hq : k = 22 := by omega
                subst k
                exact finiteCap23Ok.down
              · have hq : k = 23 := by omega
                subst k
                exact finiteCap24Ok.down
            · by_cases hsplit25 : k < 25
              · have hq : k = 24 := by omega
                subst k
                exact finiteCap25Ok.down
              · by_cases hsplit26 : k < 26
                · have hq : k = 25 := by omega
                  subst k
                  exact finiteCap26Ok.down
                · have hq : k = 26 := by omega
                  subst k
                  exact finiteCap27Ok.down
        · by_cases hsplit31 : k < 31
          · by_cases hsplit29 : k < 29
            · by_cases hsplit28 : k < 28
              · have hq : k = 27 := by omega
                subst k
                exact finiteCap28Ok.down
              · have hq : k = 28 := by omega
                subst k
                exact finiteCap29Ok.down
            · by_cases hsplit30 : k < 30
              · have hq : k = 29 := by omega
                subst k
                exact finiteCap30Ok.down
              · have hq : k = 30 := by omega
                subst k
                exact finiteCap31Ok.down
          · by_cases hsplit33 : k < 33
            · by_cases hsplit32 : k < 32
              · have hq : k = 31 := by omega
                subst k
                exact finiteCap32Ok.down
              · have hq : k = 32 := by omega
                subst k
                exact finiteCap33Ok.down
            · by_cases hsplit34 : k < 34
              · have hq : k = 33 := by omega
                subst k
                exact finiteCap34Ok.down
              · by_cases hsplit35 : k < 35
                · have hq : k = 34 := by omega
                  subst k
                  exact finiteCap35Ok.down
                · have hq : k = 35 := by omega
                  subst k
                  exact finiteCap36Ok.down
    · by_cases hsplit54 : k < 54
      · by_cases hsplit45 : k < 45
        · by_cases hsplit40 : k < 40
          · by_cases hsplit38 : k < 38
            · by_cases hsplit37 : k < 37
              · have hq : k = 36 := by omega
                subst k
                exact finiteCap37Ok.down
              · have hq : k = 37 := by omega
                subst k
                exact finiteCap38Ok.down
            · by_cases hsplit39 : k < 39
              · have hq : k = 38 := by omega
                subst k
                exact finiteCap39Ok.down
              · have hq : k = 39 := by omega
                subst k
                exact finiteCap40Ok.down
          · by_cases hsplit42 : k < 42
            · by_cases hsplit41 : k < 41
              · have hq : k = 40 := by omega
                subst k
                exact finiteCap41Ok.down
              · have hq : k = 41 := by omega
                subst k
                exact finiteCap42Ok.down
            · by_cases hsplit43 : k < 43
              · have hq : k = 42 := by omega
                subst k
                exact finiteCap43Ok.down
              · by_cases hsplit44 : k < 44
                · have hq : k = 43 := by omega
                  subst k
                  exact finiteCap44Ok.down
                · have hq : k = 44 := by omega
                  subst k
                  exact finiteCap45Ok.down
        · by_cases hsplit49 : k < 49
          · by_cases hsplit47 : k < 47
            · by_cases hsplit46 : k < 46
              · have hq : k = 45 := by omega
                subst k
                exact finiteCap46Ok.down
              · have hq : k = 46 := by omega
                subst k
                exact finiteCap47Ok.down
            · by_cases hsplit48 : k < 48
              · have hq : k = 47 := by omega
                subst k
                exact finiteCap48Ok.down
              · have hq : k = 48 := by omega
                subst k
                exact finiteCap49Ok.down
          · by_cases hsplit51 : k < 51
            · by_cases hsplit50 : k < 50
              · have hq : k = 49 := by omega
                subst k
                exact finiteCap50Ok.down
              · have hq : k = 50 := by omega
                subst k
                exact finiteCap51Ok.down
            · by_cases hsplit52 : k < 52
              · have hq : k = 51 := by omega
                subst k
                exact finiteCap52Ok.down
              · by_cases hsplit53 : k < 53
                · have hq : k = 52 := by omega
                  subst k
                  exact finiteCap53Ok.down
                · have hq : k = 53 := by omega
                  subst k
                  exact finiteCap54Ok.down
      · by_cases hsplit63 : k < 63
        · by_cases hsplit58 : k < 58
          · by_cases hsplit56 : k < 56
            · by_cases hsplit55 : k < 55
              · have hq : k = 54 := by omega
                subst k
                exact finiteCap55Ok.down
              · have hq : k = 55 := by omega
                subst k
                exact finiteCap56Ok.down
            · by_cases hsplit57 : k < 57
              · have hq : k = 56 := by omega
                subst k
                exact finiteCap57Ok.down
              · have hq : k = 57 := by omega
                subst k
                exact finiteCap58Ok.down
          · by_cases hsplit60 : k < 60
            · by_cases hsplit59 : k < 59
              · have hq : k = 58 := by omega
                subst k
                exact finiteCap59Ok.down
              · have hq : k = 59 := by omega
                subst k
                exact finiteCap60Ok.down
            · by_cases hsplit61 : k < 61
              · have hq : k = 60 := by omega
                subst k
                exact finiteCap61Ok.down
              · by_cases hsplit62 : k < 62
                · have hq : k = 61 := by omega
                  subst k
                  exact finiteCap62Ok.down
                · have hq : k = 62 := by omega
                  subst k
                  exact finiteCap63Ok.down
        · by_cases hsplit67 : k < 67
          · by_cases hsplit65 : k < 65
            · by_cases hsplit64 : k < 64
              · have hq : k = 63 := by omega
                subst k
                exact finiteCap64Ok.down
              · have hq : k = 64 := by omega
                subst k
                exact finiteCap65Ok.down
            · by_cases hsplit66 : k < 66
              · have hq : k = 65 := by omega
                subst k
                exact finiteCap66Ok.down
              · have hq : k = 66 := by omega
                subst k
                exact finiteCap67Ok.down
          · by_cases hsplit69 : k < 69
            · by_cases hsplit68 : k < 68
              · have hq : k = 67 := by omega
                subst k
                exact finiteCap68Ok.down
              · have hq : k = 68 := by omega
                subst k
                exact finiteCap69Ok.down
            · by_cases hsplit70 : k < 70
              · have hq : k = 69 := by omega
                subst k
                exact finiteCap70Ok.down
              · by_cases hsplit71 : k < 71
                · have hq : k = 70 := by omega
                  subst k
                  exact finiteCap71Ok.down
                · have hq : k = 71 := by omega
                  subst k
                  exact finiteCap72Ok.down
  · by_cases hsplit108 : k < 108
    · by_cases hsplit90 : k < 90
      · by_cases hsplit81 : k < 81
        · by_cases hsplit76 : k < 76
          · by_cases hsplit74 : k < 74
            · by_cases hsplit73 : k < 73
              · have hq : k = 72 := by omega
                subst k
                exact finiteCap73Ok.down
              · have hq : k = 73 := by omega
                subst k
                exact finiteCap74Ok.down
            · by_cases hsplit75 : k < 75
              · have hq : k = 74 := by omega
                subst k
                exact finiteCap75Ok.down
              · have hq : k = 75 := by omega
                subst k
                exact finiteCap76Ok.down
          · by_cases hsplit78 : k < 78
            · by_cases hsplit77 : k < 77
              · have hq : k = 76 := by omega
                subst k
                exact finiteCap77Ok.down
              · have hq : k = 77 := by omega
                subst k
                exact finiteCap78Ok.down
            · by_cases hsplit79 : k < 79
              · have hq : k = 78 := by omega
                subst k
                exact finiteCap79Ok.down
              · by_cases hsplit80 : k < 80
                · have hq : k = 79 := by omega
                  subst k
                  exact finiteCap80Ok.down
                · have hq : k = 80 := by omega
                  subst k
                  exact finiteCap81Ok.down
        · by_cases hsplit85 : k < 85
          · by_cases hsplit83 : k < 83
            · by_cases hsplit82 : k < 82
              · have hq : k = 81 := by omega
                subst k
                exact finiteCap82Ok.down
              · have hq : k = 82 := by omega
                subst k
                exact finiteCap83Ok.down
            · by_cases hsplit84 : k < 84
              · have hq : k = 83 := by omega
                subst k
                exact finiteCap84Ok.down
              · have hq : k = 84 := by omega
                subst k
                exact finiteCap85Ok.down
          · by_cases hsplit87 : k < 87
            · by_cases hsplit86 : k < 86
              · have hq : k = 85 := by omega
                subst k
                exact finiteCap86Ok.down
              · have hq : k = 86 := by omega
                subst k
                exact finiteCap87Ok.down
            · by_cases hsplit88 : k < 88
              · have hq : k = 87 := by omega
                subst k
                exact finiteCap88Ok.down
              · by_cases hsplit89 : k < 89
                · have hq : k = 88 := by omega
                  subst k
                  exact finiteCap89Ok.down
                · have hq : k = 89 := by omega
                  subst k
                  exact finiteCap90Ok.down
      · by_cases hsplit99 : k < 99
        · by_cases hsplit94 : k < 94
          · by_cases hsplit92 : k < 92
            · by_cases hsplit91 : k < 91
              · have hq : k = 90 := by omega
                subst k
                exact finiteCap91Ok.down
              · have hq : k = 91 := by omega
                subst k
                exact finiteCap92Ok.down
            · by_cases hsplit93 : k < 93
              · have hq : k = 92 := by omega
                subst k
                exact finiteCap93Ok.down
              · have hq : k = 93 := by omega
                subst k
                exact finiteCap94Ok.down
          · by_cases hsplit96 : k < 96
            · by_cases hsplit95 : k < 95
              · have hq : k = 94 := by omega
                subst k
                exact finiteCap95Ok.down
              · have hq : k = 95 := by omega
                subst k
                exact finiteCap96Ok.down
            · by_cases hsplit97 : k < 97
              · have hq : k = 96 := by omega
                subst k
                exact finiteCap97Ok.down
              · by_cases hsplit98 : k < 98
                · have hq : k = 97 := by omega
                  subst k
                  exact finiteCap98Ok.down
                · have hq : k = 98 := by omega
                  subst k
                  exact finiteCap99Ok.down
        · by_cases hsplit103 : k < 103
          · by_cases hsplit101 : k < 101
            · by_cases hsplit100 : k < 100
              · have hq : k = 99 := by omega
                subst k
                exact finiteCap100Ok.down
              · have hq : k = 100 := by omega
                subst k
                exact finiteCap101Ok.down
            · by_cases hsplit102 : k < 102
              · have hq : k = 101 := by omega
                subst k
                exact finiteCap102Ok.down
              · have hq : k = 102 := by omega
                subst k
                exact finiteCap103Ok.down
          · by_cases hsplit105 : k < 105
            · by_cases hsplit104 : k < 104
              · have hq : k = 103 := by omega
                subst k
                exact finiteCap104Ok.down
              · have hq : k = 104 := by omega
                subst k
                exact finiteCap105Ok.down
            · by_cases hsplit106 : k < 106
              · have hq : k = 105 := by omega
                subst k
                exact finiteCap106Ok.down
              · by_cases hsplit107 : k < 107
                · have hq : k = 106 := by omega
                  subst k
                  exact finiteCap107Ok.down
                · have hq : k = 107 := by omega
                  subst k
                  exact finiteCap108Ok.down
    · by_cases hsplit126 : k < 126
      · by_cases hsplit117 : k < 117
        · by_cases hsplit112 : k < 112
          · by_cases hsplit110 : k < 110
            · by_cases hsplit109 : k < 109
              · have hq : k = 108 := by omega
                subst k
                exact finiteCap109Ok.down
              · have hq : k = 109 := by omega
                subst k
                exact finiteCap110Ok.down
            · by_cases hsplit111 : k < 111
              · have hq : k = 110 := by omega
                subst k
                exact finiteCap111Ok.down
              · have hq : k = 111 := by omega
                subst k
                exact finiteCap112Ok.down
          · by_cases hsplit114 : k < 114
            · by_cases hsplit113 : k < 113
              · have hq : k = 112 := by omega
                subst k
                exact finiteCap113Ok.down
              · have hq : k = 113 := by omega
                subst k
                exact finiteCap114Ok.down
            · by_cases hsplit115 : k < 115
              · have hq : k = 114 := by omega
                subst k
                exact finiteCap115Ok.down
              · by_cases hsplit116 : k < 116
                · have hq : k = 115 := by omega
                  subst k
                  exact finiteCap116Ok.down
                · have hq : k = 116 := by omega
                  subst k
                  exact finiteCap117Ok.down
        · by_cases hsplit121 : k < 121
          · by_cases hsplit119 : k < 119
            · by_cases hsplit118 : k < 118
              · have hq : k = 117 := by omega
                subst k
                exact finiteCap118Ok.down
              · have hq : k = 118 := by omega
                subst k
                exact finiteCap119Ok.down
            · by_cases hsplit120 : k < 120
              · have hq : k = 119 := by omega
                subst k
                exact finiteCap120Ok.down
              · have hq : k = 120 := by omega
                subst k
                exact finiteCap121Ok.down
          · by_cases hsplit123 : k < 123
            · by_cases hsplit122 : k < 122
              · have hq : k = 121 := by omega
                subst k
                exact finiteCap122Ok.down
              · have hq : k = 122 := by omega
                subst k
                exact finiteCap123Ok.down
            · by_cases hsplit124 : k < 124
              · have hq : k = 123 := by omega
                subst k
                exact finiteCap124Ok.down
              · by_cases hsplit125 : k < 125
                · have hq : k = 124 := by omega
                  subst k
                  exact finiteCap125Ok.down
                · have hq : k = 125 := by omega
                  subst k
                  exact finiteCap126Ok.down
      · by_cases hsplit135 : k < 135
        · by_cases hsplit130 : k < 130
          · by_cases hsplit128 : k < 128
            · by_cases hsplit127 : k < 127
              · have hq : k = 126 := by omega
                subst k
                exact finiteCap127Ok.down
              · have hq : k = 127 := by omega
                subst k
                exact finiteCap128Ok.down
            · by_cases hsplit129 : k < 129
              · have hq : k = 128 := by omega
                subst k
                exact finiteCap129Ok.down
              · have hq : k = 129 := by omega
                subst k
                exact finiteCap130Ok.down
          · by_cases hsplit132 : k < 132
            · by_cases hsplit131 : k < 131
              · have hq : k = 130 := by omega
                subst k
                exact finiteCap131Ok.down
              · have hq : k = 131 := by omega
                subst k
                exact finiteCap132Ok.down
            · by_cases hsplit133 : k < 133
              · have hq : k = 132 := by omega
                subst k
                exact finiteCap133Ok.down
              · by_cases hsplit134 : k < 134
                · have hq : k = 133 := by omega
                  subst k
                  exact finiteCap134Ok.down
                · have hq : k = 134 := by omega
                  subst k
                  exact finiteCap135Ok.down
        · by_cases hsplit139 : k < 139
          · by_cases hsplit137 : k < 137
            · by_cases hsplit136 : k < 136
              · have hq : k = 135 := by omega
                subst k
                exact finiteCap136Ok.down
              · have hq : k = 136 := by omega
                subst k
                exact finiteCap137Ok.down
            · by_cases hsplit138 : k < 138
              · have hq : k = 137 := by omega
                subst k
                exact finiteCap138Ok.down
              · have hq : k = 138 := by omega
                subst k
                exact finiteCap139Ok.down
          · by_cases hsplit141 : k < 141
            · by_cases hsplit140 : k < 140
              · have hq : k = 139 := by omega
                subst k
                exact finiteCap140Ok.down
              · have hq : k = 140 := by omega
                subst k
                exact finiteCap141Ok.down
            · by_cases hsplit142 : k < 142
              · have hq : k = 141 := by omega
                subst k
                exact finiteCap142Ok.down
              · by_cases hsplit143 : k < 143
                · have hq : k = 142 := by omega
                  subst k
                  exact finiteCap143Ok.down
                · have hq : k = 143 := by omega
                  subst k
                  exact finiteCap144Ok.down

def mandatoryCapAt (k : ℕ) : CapFrame := (if k < 24 then (if k < 12 then (if k < 6 then (if k < 3 then (if k < 1 then mandatoryCap0 else (if k < 2 then mandatoryCap1 else mandatoryCap2)) else (if k < 4 then mandatoryCap3 else (if k < 5 then mandatoryCap4 else mandatoryCap5))) else (if k < 9 then (if k < 7 then mandatoryCap6 else (if k < 8 then mandatoryCap7 else mandatoryCap8)) else (if k < 10 then mandatoryCap9 else (if k < 11 then mandatoryCap10 else mandatoryCap11)))) else (if k < 18 then (if k < 15 then (if k < 13 then mandatoryCap12 else (if k < 14 then mandatoryCap13 else mandatoryCap14)) else (if k < 16 then mandatoryCap15 else (if k < 17 then mandatoryCap16 else mandatoryCap17))) else (if k < 21 then (if k < 19 then mandatoryCap18 else (if k < 20 then mandatoryCap19 else mandatoryCap20)) else (if k < 22 then mandatoryCap21 else (if k < 23 then mandatoryCap22 else mandatoryCap23))))) else (if k < 36 then (if k < 30 then (if k < 27 then (if k < 25 then mandatoryCap24 else (if k < 26 then mandatoryCap25 else mandatoryCap26)) else (if k < 28 then mandatoryCap27 else (if k < 29 then mandatoryCap28 else mandatoryCap29))) else (if k < 33 then (if k < 31 then mandatoryCap30 else (if k < 32 then mandatoryCap31 else mandatoryCap32)) else (if k < 34 then mandatoryCap33 else (if k < 35 then mandatoryCap34 else mandatoryCap35)))) else (if k < 42 then (if k < 39 then (if k < 37 then mandatoryCap36 else (if k < 38 then mandatoryCap37 else mandatoryCap38)) else (if k < 40 then mandatoryCap39 else (if k < 41 then mandatoryCap40 else mandatoryCap41))) else (if k < 45 then (if k < 43 then mandatoryCap42 else (if k < 44 then mandatoryCap43 else mandatoryCap44)) else (if k < 47 then (if k < 46 then mandatoryCap45 else mandatoryCap46) else (if k < 48 then mandatoryCap47 else mandatoryCap48))))))

theorem mandatoryCapAt_step (k : ℕ) (hk : k < 48) :
    checkCapRow 7 (Fin.ofNat 12 (48-1-k)) (mandatoryCapAt (k+1)) (mandatoryCapAt k) = true := by
  by_cases hsplit24 : k < 24
  · by_cases hsplit12 : k < 12
    · by_cases hsplit6 : k < 6
      · by_cases hsplit3 : k < 3
        · by_cases hsplit1 : k < 1
          · have hq : k = 0 := by omega
            subst k
            exact mandatoryCap1Ok.down
          · by_cases hsplit2 : k < 2
            · have hq : k = 1 := by omega
              subst k
              exact mandatoryCap2Ok.down
            · have hq : k = 2 := by omega
              subst k
              exact mandatoryCap3Ok.down
        · by_cases hsplit4 : k < 4
          · have hq : k = 3 := by omega
            subst k
            exact mandatoryCap4Ok.down
          · by_cases hsplit5 : k < 5
            · have hq : k = 4 := by omega
              subst k
              exact mandatoryCap5Ok.down
            · have hq : k = 5 := by omega
              subst k
              exact mandatoryCap6Ok.down
      · by_cases hsplit9 : k < 9
        · by_cases hsplit7 : k < 7
          · have hq : k = 6 := by omega
            subst k
            exact mandatoryCap7Ok.down
          · by_cases hsplit8 : k < 8
            · have hq : k = 7 := by omega
              subst k
              exact mandatoryCap8Ok.down
            · have hq : k = 8 := by omega
              subst k
              exact mandatoryCap9Ok.down
        · by_cases hsplit10 : k < 10
          · have hq : k = 9 := by omega
            subst k
            exact mandatoryCap10Ok.down
          · by_cases hsplit11 : k < 11
            · have hq : k = 10 := by omega
              subst k
              exact mandatoryCap11Ok.down
            · have hq : k = 11 := by omega
              subst k
              exact mandatoryCap12Ok.down
    · by_cases hsplit18 : k < 18
      · by_cases hsplit15 : k < 15
        · by_cases hsplit13 : k < 13
          · have hq : k = 12 := by omega
            subst k
            exact mandatoryCap13Ok.down
          · by_cases hsplit14 : k < 14
            · have hq : k = 13 := by omega
              subst k
              exact mandatoryCap14Ok.down
            · have hq : k = 14 := by omega
              subst k
              exact mandatoryCap15Ok.down
        · by_cases hsplit16 : k < 16
          · have hq : k = 15 := by omega
            subst k
            exact mandatoryCap16Ok.down
          · by_cases hsplit17 : k < 17
            · have hq : k = 16 := by omega
              subst k
              exact mandatoryCap17Ok.down
            · have hq : k = 17 := by omega
              subst k
              exact mandatoryCap18Ok.down
      · by_cases hsplit21 : k < 21
        · by_cases hsplit19 : k < 19
          · have hq : k = 18 := by omega
            subst k
            exact mandatoryCap19Ok.down
          · by_cases hsplit20 : k < 20
            · have hq : k = 19 := by omega
              subst k
              exact mandatoryCap20Ok.down
            · have hq : k = 20 := by omega
              subst k
              exact mandatoryCap21Ok.down
        · by_cases hsplit22 : k < 22
          · have hq : k = 21 := by omega
            subst k
            exact mandatoryCap22Ok.down
          · by_cases hsplit23 : k < 23
            · have hq : k = 22 := by omega
              subst k
              exact mandatoryCap23Ok.down
            · have hq : k = 23 := by omega
              subst k
              exact mandatoryCap24Ok.down
  · by_cases hsplit36 : k < 36
    · by_cases hsplit30 : k < 30
      · by_cases hsplit27 : k < 27
        · by_cases hsplit25 : k < 25
          · have hq : k = 24 := by omega
            subst k
            exact mandatoryCap25Ok.down
          · by_cases hsplit26 : k < 26
            · have hq : k = 25 := by omega
              subst k
              exact mandatoryCap26Ok.down
            · have hq : k = 26 := by omega
              subst k
              exact mandatoryCap27Ok.down
        · by_cases hsplit28 : k < 28
          · have hq : k = 27 := by omega
            subst k
            exact mandatoryCap28Ok.down
          · by_cases hsplit29 : k < 29
            · have hq : k = 28 := by omega
              subst k
              exact mandatoryCap29Ok.down
            · have hq : k = 29 := by omega
              subst k
              exact mandatoryCap30Ok.down
      · by_cases hsplit33 : k < 33
        · by_cases hsplit31 : k < 31
          · have hq : k = 30 := by omega
            subst k
            exact mandatoryCap31Ok.down
          · by_cases hsplit32 : k < 32
            · have hq : k = 31 := by omega
              subst k
              exact mandatoryCap32Ok.down
            · have hq : k = 32 := by omega
              subst k
              exact mandatoryCap33Ok.down
        · by_cases hsplit34 : k < 34
          · have hq : k = 33 := by omega
            subst k
            exact mandatoryCap34Ok.down
          · by_cases hsplit35 : k < 35
            · have hq : k = 34 := by omega
              subst k
              exact mandatoryCap35Ok.down
            · have hq : k = 35 := by omega
              subst k
              exact mandatoryCap36Ok.down
    · by_cases hsplit42 : k < 42
      · by_cases hsplit39 : k < 39
        · by_cases hsplit37 : k < 37
          · have hq : k = 36 := by omega
            subst k
            exact mandatoryCap37Ok.down
          · by_cases hsplit38 : k < 38
            · have hq : k = 37 := by omega
              subst k
              exact mandatoryCap38Ok.down
            · have hq : k = 38 := by omega
              subst k
              exact mandatoryCap39Ok.down
        · by_cases hsplit40 : k < 40
          · have hq : k = 39 := by omega
            subst k
            exact mandatoryCap40Ok.down
          · by_cases hsplit41 : k < 41
            · have hq : k = 40 := by omega
              subst k
              exact mandatoryCap41Ok.down
            · have hq : k = 41 := by omega
              subst k
              exact mandatoryCap42Ok.down
      · by_cases hsplit45 : k < 45
        · by_cases hsplit43 : k < 43
          · have hq : k = 42 := by omega
            subst k
            exact mandatoryCap43Ok.down
          · by_cases hsplit44 : k < 44
            · have hq : k = 43 := by omega
              subst k
              exact mandatoryCap44Ok.down
            · have hq : k = 44 := by omega
              subst k
              exact mandatoryCap45Ok.down
        · by_cases hsplit46 : k < 46
          · have hq : k = 45 := by omega
            subst k
            exact mandatoryCap46Ok.down
          · by_cases hsplit47 : k < 47
            · have hq : k = 46 := by omega
              subst k
              exact mandatoryCap47Ok.down
            · have hq : k = 47 := by omega
              subst k
              exact mandatoryCap48Ok.down

def phaseTable0 (k : ℕ) : CapFrame := (if k < 6 then (if k < 3 then (if k < 1 then phaseCap0_0 else (if k < 2 then phaseCap0_1 else phaseCap0_2)) else (if k < 4 then phaseCap0_3 else (if k < 5 then phaseCap0_4 else phaseCap0_5))) else (if k < 9 then (if k < 7 then phaseCap0_6 else (if k < 8 then phaseCap0_7 else phaseCap0_8)) else (if k < 10 then phaseCap0_9 else (if k < 11 then phaseCap0_10 else phaseCap0_11))))

def phaseTable1 (k : ℕ) : CapFrame := (if k < 6 then (if k < 3 then (if k < 1 then phaseCap1_0 else (if k < 2 then phaseCap1_1 else phaseCap1_2)) else (if k < 4 then phaseCap1_3 else (if k < 5 then phaseCap1_4 else phaseCap1_5))) else (if k < 9 then (if k < 7 then phaseCap1_6 else (if k < 8 then phaseCap1_7 else phaseCap1_8)) else (if k < 10 then phaseCap1_9 else (if k < 11 then phaseCap1_10 else phaseCap1_11))))

def phaseTable2 (k : ℕ) : CapFrame := (if k < 6 then (if k < 3 then (if k < 1 then phaseCap2_0 else (if k < 2 then phaseCap2_1 else phaseCap2_2)) else (if k < 4 then phaseCap2_3 else (if k < 5 then phaseCap2_4 else phaseCap2_5))) else (if k < 9 then (if k < 7 then phaseCap2_6 else (if k < 8 then phaseCap2_7 else phaseCap2_8)) else (if k < 10 then phaseCap2_9 else (if k < 11 then phaseCap2_10 else phaseCap2_11))))

def phaseTable3 (k : ℕ) : CapFrame := (if k < 6 then (if k < 3 then (if k < 1 then phaseCap3_0 else (if k < 2 then phaseCap3_1 else phaseCap3_2)) else (if k < 4 then phaseCap3_3 else (if k < 5 then phaseCap3_4 else phaseCap3_5))) else (if k < 9 then (if k < 7 then phaseCap3_6 else (if k < 8 then phaseCap3_7 else phaseCap3_8)) else (if k < 10 then phaseCap3_9 else (if k < 11 then phaseCap3_10 else phaseCap3_11))))

def phaseTable4 (k : ℕ) : CapFrame := (if k < 6 then (if k < 3 then (if k < 1 then phaseCap4_0 else (if k < 2 then phaseCap4_1 else phaseCap4_2)) else (if k < 4 then phaseCap4_3 else (if k < 5 then phaseCap4_4 else phaseCap4_5))) else (if k < 9 then (if k < 7 then phaseCap4_6 else (if k < 8 then phaseCap4_7 else phaseCap4_8)) else (if k < 10 then phaseCap4_9 else (if k < 11 then phaseCap4_10 else phaseCap4_11))))

def phaseTable5 (k : ℕ) : CapFrame := (if k < 6 then (if k < 3 then (if k < 1 then phaseCap5_0 else (if k < 2 then phaseCap5_1 else phaseCap5_2)) else (if k < 4 then phaseCap5_3 else (if k < 5 then phaseCap5_4 else phaseCap5_5))) else (if k < 9 then (if k < 7 then phaseCap5_6 else (if k < 8 then phaseCap5_7 else phaseCap5_8)) else (if k < 10 then phaseCap5_9 else (if k < 11 then phaseCap5_10 else phaseCap5_11))))

def phaseTable (k : ℕ) : ℕ → CapFrame := (if k < 3 then (if k < 1 then phaseTable0 else (if k < 2 then phaseTable1 else phaseTable2)) else (if k < 4 then phaseTable3 else (if k < 5 then phaseTable4 else phaseTable5)))

def prevPhase (q : ℕ) : ℕ := (q+5)%6

theorem phaseTable_step (q : Fin 6) (r : Fin 12) :
    checkCapRow 7 r (phaseTable q.val r.val)
      (if r.val=11 then phaseTable (prevPhase q.val) 0 else phaseTable q.val (r.val+1)) = true := by
  fin_cases q <;> fin_cases r

  · exact phaseCap0_0Ok.down
  · exact phaseCap0_1Ok.down
  · exact phaseCap0_2Ok.down
  · exact phaseCap0_3Ok.down
  · exact phaseCap0_4Ok.down
  · exact phaseCap0_5Ok.down
  · exact phaseCap0_6Ok.down
  · exact phaseCap0_7Ok.down
  · exact phaseCap0_8Ok.down
  · exact phaseCap0_9Ok.down
  · exact phaseCap0_10Ok.down
  · exact phaseCap0_11Ok.down
  · exact phaseCap1_0Ok.down
  · exact phaseCap1_1Ok.down
  · exact phaseCap1_2Ok.down
  · exact phaseCap1_3Ok.down
  · exact phaseCap1_4Ok.down
  · exact phaseCap1_5Ok.down
  · exact phaseCap1_6Ok.down
  · exact phaseCap1_7Ok.down
  · exact phaseCap1_8Ok.down
  · exact phaseCap1_9Ok.down
  · exact phaseCap1_10Ok.down
  · exact phaseCap1_11Ok.down
  · exact phaseCap2_0Ok.down
  · exact phaseCap2_1Ok.down
  · exact phaseCap2_2Ok.down
  · exact phaseCap2_3Ok.down
  · exact phaseCap2_4Ok.down
  · exact phaseCap2_5Ok.down
  · exact phaseCap2_6Ok.down
  · exact phaseCap2_7Ok.down
  · exact phaseCap2_8Ok.down
  · exact phaseCap2_9Ok.down
  · exact phaseCap2_10Ok.down
  · exact phaseCap2_11Ok.down
  · exact phaseCap3_0Ok.down
  · exact phaseCap3_1Ok.down
  · exact phaseCap3_2Ok.down
  · exact phaseCap3_3Ok.down
  · exact phaseCap3_4Ok.down
  · exact phaseCap3_5Ok.down
  · exact phaseCap3_6Ok.down
  · exact phaseCap3_7Ok.down
  · exact phaseCap3_8Ok.down
  · exact phaseCap3_9Ok.down
  · exact phaseCap3_10Ok.down
  · exact phaseCap3_11Ok.down
  · exact phaseCap4_0Ok.down
  · exact phaseCap4_1Ok.down
  · exact phaseCap4_2Ok.down
  · exact phaseCap4_3Ok.down
  · exact phaseCap4_4Ok.down
  · exact phaseCap4_5Ok.down
  · exact phaseCap4_6Ok.down
  · exact phaseCap4_7Ok.down
  · exact phaseCap4_8Ok.down
  · exact phaseCap4_9Ok.down
  · exact phaseCap4_10Ok.down
  · exact phaseCap4_11Ok.down
  · exact phaseCap5_0Ok.down
  · exact phaseCap5_1Ok.down
  · exact phaseCap5_2Ok.down
  · exact phaseCap5_3Ok.down
  · exact phaseCap5_4Ok.down
  · exact phaseCap5_5Ok.down
  · exact phaseCap5_6Ok.down
  · exact phaseCap5_7Ok.down
  · exact phaseCap5_8Ok.down
  · exact phaseCap5_9Ok.down
  · exact phaseCap5_10Ok.down
  · exact phaseCap5_11Ok.down

def finiteGridFrames (n i : ℕ) : CapFrame := finiteCapAt (n*12-i)

theorem finiteGridFrames_step (n i : ℕ) (hn : n ≤ 12) (hi : i < n*12) :
    checkCapRow 5 (scanRow i) (finiteGridFrames n i) (finiteGridFrames n (i+1)) = true := by
  let k := n*12-(i+1)
  have hrow : scanRow i = Fin.ofNat 12 (144-1-k) := by
    apply Fin.ext
    simp only [scanRow, Fin.val_ofNat]
    dsimp [k]
    omega
  have hsrc : n*12-i = k+1 := by dsimp [k]; omega
  unfold finiteGridFrames
  rw [hsrc, hrow]
  exact finiteCapAt_step k (by dsimp [k]; omega)

theorem finiteGrid_segment {n : ℕ} (hn : n ≤ 12)
    (board : GridOccupancy) (hd : degreeBound board) (hs : rowSupport board) (hq : noSquares board)
    {i : ℕ} (hi : i ≤ n*12) :
    capScanWeight 5 board (n*12) ≤ prefixRoom (finiteGridFrames n i) (gridPrefix board i) := by
  have h := capScan_segment 5 (Or.inl rfl) board hd hs hq (finiteGridFrames n) i (n*12-i)
    (fun j hj hlt => finiteGridFrames_step n j hn (by omega))
  rw [show i+(n*12-i) = n*12 by omega] at h
  have htable : finiteGridFrames n (n*12) = emptyFrame := by simp [finiteGridFrames, finiteCapAt, finiteCap0]
  rw [htable, scoreAt_emptyFrame, zero_add] at h
  rwa [prefixRoom_grid, add_comm]

def terminalCapOk (table : CapFrame) : Bool :=
  ([false,true].flatMap fun a => [false,true].map fun b => (a,b)).all fun (w,h) =>
    packedCheck (frameGet table w h) (frameGet emptyFrame w h) (511*packedUnits) 0 0

theorem terminalCap_sound (table : CapFrame) (hc : terminalCapOk table = true)
    (board : GridOccupancy) (r : Fin 12) (c : ℤ) : 0 ≤ scanFrameScore table board r c := by
  let w := sweepWest board r c
  let u := sweepDigits board r c 2 == 3
  let i := scanCapIndex board r c
  have ht := List.all_eq_true.mp hc (w,u) (by
    apply List.mem_flatMap.mpr
    refine ⟨w, by cases w <;> simp, ?_⟩
    cases u <;> simp)
  have hi : i < 3^12 := scanCapIndex_lt _ _ _
  have hm : scoreField (511*packedUnits) i = 511 := by
    rw [scoreField_scale _ _ (fun j => by rw [scoreField_units]; split <;> decide),
      scoreField_units, if_pos hi]
  have h := packedCheck_sound ht (by decide) hi hi (by simp) hm
  change scanFrameScore emptyFrame board r c + 0 ≤ scanFrameScore table board r c at h
  rwa [scoreAt_emptyFrame, add_zero] at h

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def phaseTerminal : PLift (terminalCapOk phaseCap0_0 = true) := ⟨by decide +kernel⟩

def phaseGridFrames (n i : ℕ) : CapFrame :=
  phaseTable ((n-i/12)%6) (i%12)

theorem phaseGridFrames_step (n i : ℕ) (hi : i < n*12) :
    checkCapRow 7 (scanRow i) (phaseGridFrames n i) (phaseGridFrames n (i+1)) = true := by
  have h := phaseTable_step (Fin.ofNat 6 (n-i/12)) (scanRow i)
  simp only [scanRow, Fin.val_ofNat] at h
  unfold phaseGridFrames
  by_cases hr : i%12 = 11
  · have hp : (n-(i+1)/12)%6 = prevPhase ((n-i/12)%6) := by
      unfold prevPhase
      omega
    have hz : (i+1)%12 = 0 := by omega
    rw [hp, hz]
    simpa [hr, scanRow] using h
  · have hp : (i+1)/12 = i/12 := by omega
    have hz : (i+1)%12 = i%12+1 := by omega
    rw [hp, hz]
    simpa [hr, scanRow] using h

theorem phaseGrid_final (board : GridOccupancy) (n : ℕ) :
    0 ≤ scanFrameScore (phaseGridFrames n (n*12)) board 0 n := by
  have ht : phaseGridFrames n (n*12) = phaseCap0_0 := by
    simp [phaseGridFrames, phaseTable, phaseTable0]
  rw [ht]
  exact terminalCap_sound _ phaseTerminal.down _ _ _

theorem phaseGrid_segment (board : GridOccupancy) (hd : degreeBound board)
    (hs : rowSupport board) (hq : noSquares board)
    (n i : ℕ) (hi : i ≤ n*12) :
    capScanWeight 7 board (n*12) ≤
      scanFrameScore (phaseGridFrames n i) board (scanRow i) (scanColumn i) +
      capScanWeight 7 board i := by
  have h := capScan_segment 7 (Or.inr rfl) board hd hs hq (phaseGridFrames n) i (n*12-i)
    (fun j hj hj' => phaseGridFrames_step n j (by omega))
  rw [show i+(n*12-i) = n*12 by omega] at h
  have h₁ : scanRow (n*12) = 0 := by apply Fin.ext; simp [scanRow]
  have h₂ : scanColumn (n*12) = (n:ℤ) := by simp [scanColumn]
  rw [h₁,h₂] at h
  have hz := phaseGrid_final board n
  omega

theorem mandatoryGrid_segment (board : GridOccupancy) (hd : degreeBound board)
    (hs : rowSupport board) (hq : noSquares board) (n : ℕ)
    (hn : 4 ≤ n) (hr : n%6 = 3) :
    capScanWeight 7 board (n*12) ≤ scanFrameScore mandatoryCap48 board 0 0 := by
  have hphase := phaseGrid_segment board hd hs hq n 48 (by omega)
  have hmandatory := capScan_segment 7 (Or.inr rfl) board hd hs hq
    (fun i => mandatoryCapAt (48-i)) 0 48 (fun i hi hj => by
      have ht : scanRow i = Fin.ofNat 12 (48-1-(48-(i+1))) := by
        apply Fin.ext
        simp only [scanRow, Fin.val_ofNat]
        omega
      have he : 48-i = (48-(i+1))+1 := by omega
      rw [ht, he]
      exact mandatoryCapAt_step _ (by omega))
  have hh : phaseGridFrames n 48 = phaseCap5_0 := by
    have he : (n-4)%6 = 5 := by omega
    simp [phaseGridFrames, he, phaseTable, phaseTable5]
  rw [hh] at hphase
  change scanFrameScore phaseCap5_0 board (scanRow 48) (scanColumn 48) +
      capScanWeight 7 board 48 ≤ scanFrameScore mandatoryCap48 board 0 0 +
        capScanWeight 7 board 0 at hmandatory
  have hz : capScanWeight 7 board 0 = 0 := by simp [capScanWeight]
  rw [hz, add_zero] at hmandatory
  exact hphase.trans hmandatory

theorem tailCap_bound {n : ℕ} {l : List (Fin 12 × Fin n)} (hn : 13 ≤ n)
    (hl : IsSnake l) : l.length ≤ prediction n := by
  by_cases hne : 0 < l.length
  · have hs := (snake_capScan hl hne 7).1
    have hd := snakeBoard_degreeBound hl
    have hrows := snakeBoard_rowSupport l
    have hsq := snakeBoard_noSquares hl
    have hcols := snakeBoard_columnSupport l
    have hZeroRow : scanRow 0 = 0 := rfl
    have hZeroCol : scanColumn 0 = 0 := rfl
    have hh : capScanWeight 7 (snakeBoard l) (n*12) ≤ [8,8,8,8,8,9][n%6]! := by
      have ht : n%6 < 6 := Nat.mod_lt _ (by decide)
      interval_cases hj : n%6
      · have h := phaseGrid_segment (snakeBoard l) hd hrows hsq n 0 (by omega)
        rw [show phaseGridFrames n 0 = phaseCap0_0 by simp [phaseGridFrames,hj,phaseTable,phaseTable0],
          hZeroRow, hZeroCol, capScanStart_eq _ _ n hcols, phaseStart0.down] at h
        simpa [capScanWeight,hj] using h
      · have h := phaseGrid_segment (snakeBoard l) hd hrows hsq n 0 (by omega)
        rw [show phaseGridFrames n 0 = phaseCap1_0 by simp [phaseGridFrames,hj,phaseTable,phaseTable1],
          hZeroRow, hZeroCol, capScanStart_eq _ _ n hcols, phaseStart1.down] at h
        simpa [capScanWeight,hj] using h
      · have h := phaseGrid_segment (snakeBoard l) hd hrows hsq n 0 (by omega)
        rw [show phaseGridFrames n 0 = phaseCap2_0 by simp [phaseGridFrames,hj,phaseTable,phaseTable2],
          hZeroRow, hZeroCol, capScanStart_eq _ _ n hcols, phaseStart2.down] at h
        simpa [capScanWeight,hj] using h
      · have h := mandatoryGrid_segment (snakeBoard l) hd hrows hsq n (by omega) hj
        rw [capScanStart_eq _ _ n hcols, mandatoryStart.down] at h
        simpa [hj] using h
      · have h := phaseGrid_segment (snakeBoard l) hd hrows hsq n 0 (by omega)
        rw [show phaseGridFrames n 0 = phaseCap4_0 by simp [phaseGridFrames,hj,phaseTable,phaseTable4],
          hZeroRow, hZeroCol, capScanStart_eq _ _ n hcols, phaseStart4.down] at h
        simpa [capScanWeight,hj] using h
      · have h := phaseGrid_segment (snakeBoard l) hd hrows hsq n 0 (by omega)
        rw [show phaseGridFrames n 0 = phaseCap5_0 by simp [phaseGridFrames,hj,phaseTable,phaseTable5],
          hZeroRow, hZeroCol, capScanStart_eq _ _ n hcols, phaseStart5.down] at h
        simpa [capScanWeight,hj] using h
    rw [hs] at hh
    have ht : n%6 < 6 := Nat.mod_lt _ (by decide)
    unfold prediction
    simp only [if_neg (by omega : ¬ n < 13)]
    interval_cases hj : n%6 <;> norm_num [hj, residueValues] at hh ⊢ <;> omega
  · omega

abbrev ForbiddenCell := Fin 12 × Fin 12

def maskHasCell (mask : ℕ) (p : ForbiddenCell) : Bool :=
  mask / 2^(12*p.2.val+p.1.val) % 2 == 1

def cycleEntriesValid (mask : ℕ) (entries : List (ForbiddenCell × ForbiddenCell × ForbiddenCell)) : Bool :=
  let cells := entries.map Prod.fst
  entries.all fun (p,q,r) =>
    maskHasCell mask p && decide (q ∈ cells ∧ r ∈ cells ∧ q ≠ r ∧ Adj p q ∧ Adj p r)

theorem cycleEntries_obstruction (mask : ℕ) (entries : List (ForbiddenCell × ForbiddenCell × ForbiddenCell))
    (he : entries ≠ []) (hc : cycleEntriesValid mask entries = true)
    {l : List ForbiddenCell} (hl : IsSnake l)
    (hin : ∀ p, maskHasCell mask p = true → p ∈ l) : False := by
  classical
  let cells := (entries.map Prod.fst).toFinset
  have hne : cells.Nonempty := by
    cases entries with
    | nil => contradiction
    | cons p ps => exact ⟨p.1, by simp [cells]⟩
  unfold cycleEntriesValid at hc
  have hcheck := List.all_eq_true.mp hc
  have get (p : ForbiddenCell) (hp : p ∈ cells) :
      ∃ q r, (p,q,r) ∈ entries := by
    obtain ⟨⟨u,a,b⟩, he, hs⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    change u = p at hs
    subst u
    exact ⟨a,b,he⟩
  apply snake_no_closed_degree_two_set hl cells hne
  · intro p hp
    obtain ⟨q,r,h⟩ := get p hp
    have hb := hcheck _ h
    simp only [Bool.and_eq_true] at hb
    exact hin p hb.1
  · intro p hp
    obtain ⟨q,r,h⟩ := get p hp
    have hb := hcheck _ h
    simp only [Bool.and_eq_true] at hb
    have hs := of_decide_eq_true hb.2
    exact ⟨q,List.mem_toFinset.mpr hs.1,r,List.mem_toFinset.mpr hs.2.1,hs.2.2⟩


def prefix3_0 : List PrefixState := [startPrefix]

set_option maxRecDepth 4096 in
def prefix3_1 : List PrefixState := eval% (nextPrefixes 10 finiteCap35 0 prefix3_0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_1Ok : PLift (prefix3_1 = nextPrefixes 10 finiteCap35 0 prefix3_0) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix3_2 : List PrefixState := eval% (nextPrefixes 10 finiteCap34 1 prefix3_1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_2Ok : PLift (prefix3_2 = nextPrefixes 10 finiteCap34 1 prefix3_1) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix3_3 : List PrefixState := eval% (nextPrefixes 10 finiteCap33 2 prefix3_2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_3Ok : PLift (prefix3_3 = nextPrefixes 10 finiteCap33 2 prefix3_2) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix3_4 : List PrefixState := eval% (nextPrefixes 10 finiteCap32 3 prefix3_3)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_4Ok : PLift (prefix3_4 = nextPrefixes 10 finiteCap32 3 prefix3_3) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix3_5 : List PrefixState := eval% (nextPrefixes 10 finiteCap31 4 prefix3_4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_5Ok : PLift (prefix3_5 = nextPrefixes 10 finiteCap31 4 prefix3_4) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix3_6 : List PrefixState := eval% (nextPrefixes 10 finiteCap30 5 prefix3_5)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_6Ok : PLift (prefix3_6 = nextPrefixes 10 finiteCap30 5 prefix3_5) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix3_7 : List PrefixState := eval% (nextPrefixes 10 finiteCap29 6 prefix3_6)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_7Ok : PLift (prefix3_7 = nextPrefixes 10 finiteCap29 6 prefix3_6) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix3_8 : List PrefixState := eval% (nextPrefixes 10 finiteCap28 7 prefix3_7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_8Ok : PLift (prefix3_8 = nextPrefixes 10 finiteCap28 7 prefix3_7) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix3_9 : List PrefixState := eval% (nextPrefixes 10 finiteCap27 8 prefix3_8)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_9Ok : PLift (prefix3_9 = nextPrefixes 10 finiteCap27 8 prefix3_8) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix3_10 : List PrefixState := eval% (nextPrefixes 10 finiteCap26 9 prefix3_9)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_10Ok : PLift (prefix3_10 = nextPrefixes 10 finiteCap26 9 prefix3_9) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix3_11 : List PrefixState := eval% (nextPrefixes 10 finiteCap25 10 prefix3_10)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_11Ok : PLift (prefix3_11 = nextPrefixes 10 finiteCap25 10 prefix3_10) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix3_12 : List PrefixState := eval% (nextPrefixes 10 finiteCap24 11 prefix3_11)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_12Ok : PLift (prefix3_12 = nextPrefixes 10 finiteCap24 11 prefix3_11) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix3_13 : List PrefixState := eval% (nextPrefixes 10 finiteCap23 12 prefix3_12)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_13Ok : PLift (prefix3_13 = nextPrefixes 10 finiteCap23 12 prefix3_12) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix3_14 : List PrefixState := eval% (nextPrefixes 10 finiteCap22 13 prefix3_13)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_14Ok : PLift (prefix3_14 = nextPrefixes 10 finiteCap22 13 prefix3_13) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix3_15 : List PrefixState := eval% (nextPrefixes 10 finiteCap21 14 prefix3_14)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_15Ok : PLift (prefix3_15 = nextPrefixes 10 finiteCap21 14 prefix3_14) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix3_16 : List PrefixState := eval% (nextPrefixes 10 finiteCap20 15 prefix3_15)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_16Ok : PLift (prefix3_16 = nextPrefixes 10 finiteCap20 15 prefix3_15) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix3_17 : List PrefixState := eval% (nextPrefixes 10 finiteCap19 16 prefix3_16)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_17Ok : PLift (prefix3_17 = nextPrefixes 10 finiteCap19 16 prefix3_16) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix3_18 : List PrefixState := eval% (nextPrefixes 10 finiteCap18 17 prefix3_17)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_18Ok : PLift (prefix3_18 = nextPrefixes 10 finiteCap18 17 prefix3_17) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix3_19 : List PrefixState := eval% (nextPrefixes 10 finiteCap17 18 prefix3_18)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_19Ok : PLift (prefix3_19 = nextPrefixes 10 finiteCap17 18 prefix3_18) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix3_20 : List PrefixState := eval% (nextPrefixes 10 finiteCap16 19 prefix3_19)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_20Ok : PLift (prefix3_20 = nextPrefixes 10 finiteCap16 19 prefix3_19) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix3_21 : List PrefixState := eval% (nextPrefixes 10 finiteCap15 20 prefix3_20)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_21Ok : PLift (prefix3_21 = nextPrefixes 10 finiteCap15 20 prefix3_20) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix3_22 : List PrefixState := eval% (nextPrefixes 10 finiteCap14 21 prefix3_21)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_22Ok : PLift (prefix3_22 = nextPrefixes 10 finiteCap14 21 prefix3_21) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix3_23 : List PrefixState := eval% (nextPrefixes 10 finiteCap13 22 prefix3_22)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_23Ok : PLift (prefix3_23 = nextPrefixes 10 finiteCap13 22 prefix3_22) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix3_24 : List PrefixState := eval% (nextPrefixes 10 finiteCap12 23 prefix3_23)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_24Ok : PLift (prefix3_24 = nextPrefixes 10 finiteCap12 23 prefix3_23) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix3_25 : List PrefixState := eval% (nextPrefixes 10 finiteCap11 24 prefix3_24)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_25Ok : PLift (prefix3_25 = nextPrefixes 10 finiteCap11 24 prefix3_24) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix3_26 : List PrefixState := eval% (nextPrefixes 10 finiteCap10 25 prefix3_25)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_26Ok : PLift (prefix3_26 = nextPrefixes 10 finiteCap10 25 prefix3_25) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix3_27 : List PrefixState := eval% (nextPrefixes 10 finiteCap9 26 prefix3_26)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_27Ok : PLift (prefix3_27 = nextPrefixes 10 finiteCap9 26 prefix3_26) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix3_28 : List PrefixState := eval% (nextPrefixes 10 finiteCap8 27 prefix3_27)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_28Ok : PLift (prefix3_28 = nextPrefixes 10 finiteCap8 27 prefix3_27) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix3_29 : List PrefixState := eval% (nextPrefixes 10 finiteCap7 28 prefix3_28)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_29Ok : PLift (prefix3_29 = nextPrefixes 10 finiteCap7 28 prefix3_28) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix3_30 : List PrefixState := eval% (nextPrefixes 10 finiteCap6 29 prefix3_29)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_30Ok : PLift (prefix3_30 = nextPrefixes 10 finiteCap6 29 prefix3_29) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix3_31 : List PrefixState := eval% (nextPrefixes 10 finiteCap5 30 prefix3_30)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_31Ok : PLift (prefix3_31 = nextPrefixes 10 finiteCap5 30 prefix3_30) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix3_32 : List PrefixState := eval% (nextPrefixes 10 finiteCap4 31 prefix3_31)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_32Ok : PLift (prefix3_32 = nextPrefixes 10 finiteCap4 31 prefix3_31) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix3_33 : List PrefixState := eval% (nextPrefixes 10 finiteCap3 32 prefix3_32)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_33Ok : PLift (prefix3_33 = nextPrefixes 10 finiteCap3 32 prefix3_32) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix3_34 : List PrefixState := eval% (nextPrefixes 10 finiteCap2 33 prefix3_33)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_34Ok : PLift (prefix3_34 = nextPrefixes 10 finiteCap2 33 prefix3_33) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix3_35 : List PrefixState := eval% (nextPrefixes 10 finiteCap1 34 prefix3_34)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_35Ok : PLift (prefix3_35 = nextPrefixes 10 finiteCap1 34 prefix3_34) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix3_36 : List PrefixState := eval% (nextPrefixes 10 finiteCap0 35 prefix3_35)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_36Ok : PLift (prefix3_36 = nextPrefixes 10 finiteCap0 35 prefix3_35) := ⟨by decide +kernel⟩

def prefix3_table (k : ℕ) : List PrefixState := (if k < 18 then (if k < 9 then (if k < 4 then (if k < 2 then (if k < 1 then prefix3_0 else prefix3_1) else (if k < 3 then prefix3_2 else prefix3_3)) else (if k < 6 then (if k < 5 then prefix3_4 else prefix3_5) else (if k < 7 then prefix3_6 else (if k < 8 then prefix3_7 else prefix3_8)))) else (if k < 13 then (if k < 11 then (if k < 10 then prefix3_9 else prefix3_10) else (if k < 12 then prefix3_11 else prefix3_12)) else (if k < 15 then (if k < 14 then prefix3_13 else prefix3_14) else (if k < 16 then prefix3_15 else (if k < 17 then prefix3_16 else prefix3_17))))) else (if k < 27 then (if k < 22 then (if k < 20 then (if k < 19 then prefix3_18 else prefix3_19) else (if k < 21 then prefix3_20 else prefix3_21)) else (if k < 24 then (if k < 23 then prefix3_22 else prefix3_23) else (if k < 25 then prefix3_24 else (if k < 26 then prefix3_25 else prefix3_26)))) else (if k < 32 then (if k < 29 then (if k < 28 then prefix3_27 else prefix3_28) else (if k < 30 then prefix3_29 else (if k < 31 then prefix3_30 else prefix3_31))) else (if k < 34 then (if k < 33 then prefix3_32 else prefix3_33) else (if k < 35 then prefix3_34 else (if k < 36 then prefix3_35 else prefix3_36))))))

theorem prefix3_step (k : ℕ) (hk : k < 36) :
    prefix3_table (k+1) = nextPrefixes 10 (finiteGridFrames 3 (k+1)) k (prefix3_table k) := by
  by_cases hsplit18 : k < 18
  · by_cases hsplit9 : k < 9
    · by_cases hsplit4 : k < 4
      · by_cases hsplit2 : k < 2
        · by_cases hsplit1 : k < 1
          · have hq : k = 0 := by omega
            subst k
            exact prefix3_1Ok.down
          · have hq : k = 1 := by omega
            subst k
            exact prefix3_2Ok.down
        · by_cases hsplit3 : k < 3
          · have hq : k = 2 := by omega
            subst k
            exact prefix3_3Ok.down
          · have hq : k = 3 := by omega
            subst k
            exact prefix3_4Ok.down
      · by_cases hsplit6 : k < 6
        · by_cases hsplit5 : k < 5
          · have hq : k = 4 := by omega
            subst k
            exact prefix3_5Ok.down
          · have hq : k = 5 := by omega
            subst k
            exact prefix3_6Ok.down
        · by_cases hsplit7 : k < 7
          · have hq : k = 6 := by omega
            subst k
            exact prefix3_7Ok.down
          · by_cases hsplit8 : k < 8
            · have hq : k = 7 := by omega
              subst k
              exact prefix3_8Ok.down
            · have hq : k = 8 := by omega
              subst k
              exact prefix3_9Ok.down
    · by_cases hsplit13 : k < 13
      · by_cases hsplit11 : k < 11
        · by_cases hsplit10 : k < 10
          · have hq : k = 9 := by omega
            subst k
            exact prefix3_10Ok.down
          · have hq : k = 10 := by omega
            subst k
            exact prefix3_11Ok.down
        · by_cases hsplit12 : k < 12
          · have hq : k = 11 := by omega
            subst k
            exact prefix3_12Ok.down
          · have hq : k = 12 := by omega
            subst k
            exact prefix3_13Ok.down
      · by_cases hsplit15 : k < 15
        · by_cases hsplit14 : k < 14
          · have hq : k = 13 := by omega
            subst k
            exact prefix3_14Ok.down
          · have hq : k = 14 := by omega
            subst k
            exact prefix3_15Ok.down
        · by_cases hsplit16 : k < 16
          · have hq : k = 15 := by omega
            subst k
            exact prefix3_16Ok.down
          · by_cases hsplit17 : k < 17
            · have hq : k = 16 := by omega
              subst k
              exact prefix3_17Ok.down
            · have hq : k = 17 := by omega
              subst k
              exact prefix3_18Ok.down
  · by_cases hsplit27 : k < 27
    · by_cases hsplit22 : k < 22
      · by_cases hsplit20 : k < 20
        · by_cases hsplit19 : k < 19
          · have hq : k = 18 := by omega
            subst k
            exact prefix3_19Ok.down
          · have hq : k = 19 := by omega
            subst k
            exact prefix3_20Ok.down
        · by_cases hsplit21 : k < 21
          · have hq : k = 20 := by omega
            subst k
            exact prefix3_21Ok.down
          · have hq : k = 21 := by omega
            subst k
            exact prefix3_22Ok.down
      · by_cases hsplit24 : k < 24
        · by_cases hsplit23 : k < 23
          · have hq : k = 22 := by omega
            subst k
            exact prefix3_23Ok.down
          · have hq : k = 23 := by omega
            subst k
            exact prefix3_24Ok.down
        · by_cases hsplit25 : k < 25
          · have hq : k = 24 := by omega
            subst k
            exact prefix3_25Ok.down
          · by_cases hsplit26 : k < 26
            · have hq : k = 25 := by omega
              subst k
              exact prefix3_26Ok.down
            · have hq : k = 26 := by omega
              subst k
              exact prefix3_27Ok.down
    · by_cases hsplit31 : k < 31
      · by_cases hsplit29 : k < 29
        · by_cases hsplit28 : k < 28
          · have hq : k = 27 := by omega
            subst k
            exact prefix3_28Ok.down
          · have hq : k = 28 := by omega
            subst k
            exact prefix3_29Ok.down
        · by_cases hsplit30 : k < 30
          · have hq : k = 29 := by omega
            subst k
            exact prefix3_30Ok.down
          · have hq : k = 30 := by omega
            subst k
            exact prefix3_31Ok.down
      · by_cases hsplit33 : k < 33
        · by_cases hsplit32 : k < 32
          · have hq : k = 31 := by omega
            subst k
            exact prefix3_32Ok.down
          · have hq : k = 32 := by omega
            subst k
            exact prefix3_33Ok.down
        · by_cases hsplit34 : k < 34
          · have hq : k = 33 := by omega
            subst k
            exact prefix3_34Ok.down
          · by_cases hsplit35 : k < 35
            · have hq : k = 34 := by omega
              subst k
              exact prefix3_35Ok.down
            · have hq : k = 35 := by omega
              subst k
              exact prefix3_36Ok.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_length : PLift (prefix3_36.length = 10) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix3_cycle : PLift ((prefix3_36.all fun s => pDeficit s == 0) = true) := ⟨by decide +kernel⟩

def prefix12_0 : List PrefixState := [startPrefix]

set_option maxRecDepth 4096 in
def prefix12_1 : List PrefixState := eval% (nextPrefixes 10 finiteCap143 0 prefix12_0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_1Ok : PLift (prefix12_1 = nextPrefixes 10 finiteCap143 0 prefix12_0) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_2 : List PrefixState := eval% (nextPrefixes 10 finiteCap142 1 prefix12_1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_2Ok : PLift (prefix12_2 = nextPrefixes 10 finiteCap142 1 prefix12_1) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_3 : List PrefixState := eval% (nextPrefixes 10 finiteCap141 2 prefix12_2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_3Ok : PLift (prefix12_3 = nextPrefixes 10 finiteCap141 2 prefix12_2) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_4 : List PrefixState := eval% (nextPrefixes 10 finiteCap140 3 prefix12_3)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_4Ok : PLift (prefix12_4 = nextPrefixes 10 finiteCap140 3 prefix12_3) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_5 : List PrefixState := eval% (nextPrefixes 10 finiteCap139 4 prefix12_4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_5Ok : PLift (prefix12_5 = nextPrefixes 10 finiteCap139 4 prefix12_4) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_6 : List PrefixState := eval% (nextPrefixes 10 finiteCap138 5 prefix12_5)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_6Ok : PLift (prefix12_6 = nextPrefixes 10 finiteCap138 5 prefix12_5) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_7 : List PrefixState := eval% (nextPrefixes 10 finiteCap137 6 prefix12_6)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_7Ok : PLift (prefix12_7 = nextPrefixes 10 finiteCap137 6 prefix12_6) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_8 : List PrefixState := eval% (nextPrefixes 10 finiteCap136 7 prefix12_7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_8Ok : PLift (prefix12_8 = nextPrefixes 10 finiteCap136 7 prefix12_7) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_9 : List PrefixState := eval% (nextPrefixes 10 finiteCap135 8 prefix12_8)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_9Ok : PLift (prefix12_9 = nextPrefixes 10 finiteCap135 8 prefix12_8) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_10 : List PrefixState := eval% (nextPrefixes 10 finiteCap134 9 prefix12_9)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_10Ok : PLift (prefix12_10 = nextPrefixes 10 finiteCap134 9 prefix12_9) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_11 : List PrefixState := eval% (nextPrefixes 10 finiteCap133 10 prefix12_10)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_11Ok : PLift (prefix12_11 = nextPrefixes 10 finiteCap133 10 prefix12_10) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_12 : List PrefixState := eval% (nextPrefixes 10 finiteCap132 11 prefix12_11)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_12Ok : PLift (prefix12_12 = nextPrefixes 10 finiteCap132 11 prefix12_11) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_13 : List PrefixState := eval% (nextPrefixes 10 finiteCap131 12 prefix12_12)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_13Ok : PLift (prefix12_13 = nextPrefixes 10 finiteCap131 12 prefix12_12) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_14 : List PrefixState := eval% (nextPrefixes 10 finiteCap130 13 prefix12_13)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_14Ok : PLift (prefix12_14 = nextPrefixes 10 finiteCap130 13 prefix12_13) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_15 : List PrefixState := eval% (nextPrefixes 10 finiteCap129 14 prefix12_14)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_15Ok : PLift (prefix12_15 = nextPrefixes 10 finiteCap129 14 prefix12_14) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_16 : List PrefixState := eval% (nextPrefixes 10 finiteCap128 15 prefix12_15)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_16Ok : PLift (prefix12_16 = nextPrefixes 10 finiteCap128 15 prefix12_15) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_17 : List PrefixState := eval% (nextPrefixes 10 finiteCap127 16 prefix12_16)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_17Ok : PLift (prefix12_17 = nextPrefixes 10 finiteCap127 16 prefix12_16) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_18 : List PrefixState := eval% (nextPrefixes 10 finiteCap126 17 prefix12_17)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_18Ok : PLift (prefix12_18 = nextPrefixes 10 finiteCap126 17 prefix12_17) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_19 : List PrefixState := eval% (nextPrefixes 10 finiteCap125 18 prefix12_18)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_19Ok : PLift (prefix12_19 = nextPrefixes 10 finiteCap125 18 prefix12_18) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_20 : List PrefixState := eval% (nextPrefixes 10 finiteCap124 19 prefix12_19)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_20Ok : PLift (prefix12_20 = nextPrefixes 10 finiteCap124 19 prefix12_19) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_21 : List PrefixState := eval% (nextPrefixes 10 finiteCap123 20 prefix12_20)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_21Ok : PLift (prefix12_21 = nextPrefixes 10 finiteCap123 20 prefix12_20) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_22 : List PrefixState := eval% (nextPrefixes 10 finiteCap122 21 prefix12_21)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_22Ok : PLift (prefix12_22 = nextPrefixes 10 finiteCap122 21 prefix12_21) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_23 : List PrefixState := eval% (nextPrefixes 10 finiteCap121 22 prefix12_22)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_23Ok : PLift (prefix12_23 = nextPrefixes 10 finiteCap121 22 prefix12_22) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_24 : List PrefixState := eval% (nextPrefixes 10 finiteCap120 23 prefix12_23)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_24Ok : PLift (prefix12_24 = nextPrefixes 10 finiteCap120 23 prefix12_23) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_25 : List PrefixState := eval% (nextPrefixes 10 finiteCap119 24 prefix12_24)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_25Ok : PLift (prefix12_25 = nextPrefixes 10 finiteCap119 24 prefix12_24) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_26 : List PrefixState := eval% (nextPrefixes 10 finiteCap118 25 prefix12_25)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_26Ok : PLift (prefix12_26 = nextPrefixes 10 finiteCap118 25 prefix12_25) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_27 : List PrefixState := eval% (nextPrefixes 10 finiteCap117 26 prefix12_26)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_27Ok : PLift (prefix12_27 = nextPrefixes 10 finiteCap117 26 prefix12_26) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_28 : List PrefixState := eval% (nextPrefixes 10 finiteCap116 27 prefix12_27)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_28Ok : PLift (prefix12_28 = nextPrefixes 10 finiteCap116 27 prefix12_27) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_29 : List PrefixState := eval% (nextPrefixes 10 finiteCap115 28 prefix12_28)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_29Ok : PLift (prefix12_29 = nextPrefixes 10 finiteCap115 28 prefix12_28) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_30 : List PrefixState := eval% (nextPrefixes 10 finiteCap114 29 prefix12_29)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_30Ok : PLift (prefix12_30 = nextPrefixes 10 finiteCap114 29 prefix12_29) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_31 : List PrefixState := eval% (nextPrefixes 10 finiteCap113 30 prefix12_30)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_31Ok : PLift (prefix12_31 = nextPrefixes 10 finiteCap113 30 prefix12_30) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_32 : List PrefixState := eval% (nextPrefixes 10 finiteCap112 31 prefix12_31)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_32Ok : PLift (prefix12_32 = nextPrefixes 10 finiteCap112 31 prefix12_31) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_33 : List PrefixState := eval% (nextPrefixes 10 finiteCap111 32 prefix12_32)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_33Ok : PLift (prefix12_33 = nextPrefixes 10 finiteCap111 32 prefix12_32) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_34 : List PrefixState := eval% (nextPrefixes 10 finiteCap110 33 prefix12_33)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_34Ok : PLift (prefix12_34 = nextPrefixes 10 finiteCap110 33 prefix12_33) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_35 : List PrefixState := eval% (nextPrefixes 10 finiteCap109 34 prefix12_34)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_35Ok : PLift (prefix12_35 = nextPrefixes 10 finiteCap109 34 prefix12_34) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_36 : List PrefixState := eval% (nextPrefixes 10 finiteCap108 35 prefix12_35)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_36Ok : PLift (prefix12_36 = nextPrefixes 10 finiteCap108 35 prefix12_35) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_37 : List PrefixState := eval% (nextPrefixes 10 finiteCap107 36 prefix12_36)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_37Ok : PLift (prefix12_37 = nextPrefixes 10 finiteCap107 36 prefix12_36) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_38 : List PrefixState := eval% (nextPrefixes 10 finiteCap106 37 prefix12_37)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_38Ok : PLift (prefix12_38 = nextPrefixes 10 finiteCap106 37 prefix12_37) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_39 : List PrefixState := eval% (nextPrefixes 10 finiteCap105 38 prefix12_38)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_39Ok : PLift (prefix12_39 = nextPrefixes 10 finiteCap105 38 prefix12_38) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_40 : List PrefixState := eval% (nextPrefixes 10 finiteCap104 39 prefix12_39)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_40Ok : PLift (prefix12_40 = nextPrefixes 10 finiteCap104 39 prefix12_39) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_41 : List PrefixState := eval% (nextPrefixes 10 finiteCap103 40 prefix12_40)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_41Ok : PLift (prefix12_41 = nextPrefixes 10 finiteCap103 40 prefix12_40) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_42 : List PrefixState := eval% (nextPrefixes 10 finiteCap102 41 prefix12_41)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_42Ok : PLift (prefix12_42 = nextPrefixes 10 finiteCap102 41 prefix12_41) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_43 : List PrefixState := eval% (nextPrefixes 10 finiteCap101 42 prefix12_42)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_43Ok : PLift (prefix12_43 = nextPrefixes 10 finiteCap101 42 prefix12_42) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_44 : List PrefixState := eval% (nextPrefixes 10 finiteCap100 43 prefix12_43)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_44Ok : PLift (prefix12_44 = nextPrefixes 10 finiteCap100 43 prefix12_43) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_45 : List PrefixState := eval% (nextPrefixes 10 finiteCap99 44 prefix12_44)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_45Ok : PLift (prefix12_45 = nextPrefixes 10 finiteCap99 44 prefix12_44) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_46 : List PrefixState := eval% (nextPrefixes 10 finiteCap98 45 prefix12_45)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_46Ok : PLift (prefix12_46 = nextPrefixes 10 finiteCap98 45 prefix12_45) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_47 : List PrefixState := eval% (nextPrefixes 10 finiteCap97 46 prefix12_46)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_47Ok : PLift (prefix12_47 = nextPrefixes 10 finiteCap97 46 prefix12_46) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_48 : List PrefixState := eval% (nextPrefixes 10 finiteCap96 47 prefix12_47)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_48Ok : PLift (prefix12_48 = nextPrefixes 10 finiteCap96 47 prefix12_47) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_49 : List PrefixState := eval% (nextPrefixes 10 finiteCap95 48 prefix12_48)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_49Ok : PLift (prefix12_49 = nextPrefixes 10 finiteCap95 48 prefix12_48) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_50 : List PrefixState := eval% (nextPrefixes 10 finiteCap94 49 prefix12_49)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_50Ok : PLift (prefix12_50 = nextPrefixes 10 finiteCap94 49 prefix12_49) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_51 : List PrefixState := eval% (nextPrefixes 10 finiteCap93 50 prefix12_50)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_51Ok : PLift (prefix12_51 = nextPrefixes 10 finiteCap93 50 prefix12_50) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_52 : List PrefixState := eval% (nextPrefixes 10 finiteCap92 51 prefix12_51)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_52Ok : PLift (prefix12_52 = nextPrefixes 10 finiteCap92 51 prefix12_51) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_53 : List PrefixState := eval% (nextPrefixes 10 finiteCap91 52 prefix12_52)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_53Ok : PLift (prefix12_53 = nextPrefixes 10 finiteCap91 52 prefix12_52) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_54 : List PrefixState := eval% (nextPrefixes 10 finiteCap90 53 prefix12_53)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_54Ok : PLift (prefix12_54 = nextPrefixes 10 finiteCap90 53 prefix12_53) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_55 : List PrefixState := eval% (nextPrefixes 10 finiteCap89 54 prefix12_54)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_55Ok : PLift (prefix12_55 = nextPrefixes 10 finiteCap89 54 prefix12_54) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_56 : List PrefixState := eval% (nextPrefixes 10 finiteCap88 55 prefix12_55)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_56Ok : PLift (prefix12_56 = nextPrefixes 10 finiteCap88 55 prefix12_55) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_57 : List PrefixState := eval% (nextPrefixes 10 finiteCap87 56 prefix12_56)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_57Ok : PLift (prefix12_57 = nextPrefixes 10 finiteCap87 56 prefix12_56) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_58 : List PrefixState := eval% (nextPrefixes 10 finiteCap86 57 prefix12_57)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_58Ok : PLift (prefix12_58 = nextPrefixes 10 finiteCap86 57 prefix12_57) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_59 : List PrefixState := eval% (nextPrefixes 10 finiteCap85 58 prefix12_58)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_59Ok : PLift (prefix12_59 = nextPrefixes 10 finiteCap85 58 prefix12_58) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_60 : List PrefixState := eval% (nextPrefixes 10 finiteCap84 59 prefix12_59)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_60Ok : PLift (prefix12_60 = nextPrefixes 10 finiteCap84 59 prefix12_59) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_61 : List PrefixState := eval% (nextPrefixes 10 finiteCap83 60 prefix12_60)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_61Ok : PLift (prefix12_61 = nextPrefixes 10 finiteCap83 60 prefix12_60) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_62 : List PrefixState := eval% (nextPrefixes 10 finiteCap82 61 prefix12_61)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_62Ok : PLift (prefix12_62 = nextPrefixes 10 finiteCap82 61 prefix12_61) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_63 : List PrefixState := eval% (nextPrefixes 10 finiteCap81 62 prefix12_62)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_63Ok : PLift (prefix12_63 = nextPrefixes 10 finiteCap81 62 prefix12_62) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_64 : List PrefixState := eval% (nextPrefixes 10 finiteCap80 63 prefix12_63)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_64Ok : PLift (prefix12_64 = nextPrefixes 10 finiteCap80 63 prefix12_63) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_65 : List PrefixState := eval% (nextPrefixes 10 finiteCap79 64 prefix12_64)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_65Ok : PLift (prefix12_65 = nextPrefixes 10 finiteCap79 64 prefix12_64) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_66 : List PrefixState := eval% (nextPrefixes 10 finiteCap78 65 prefix12_65)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_66Ok : PLift (prefix12_66 = nextPrefixes 10 finiteCap78 65 prefix12_65) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_67 : List PrefixState := eval% (nextPrefixes 10 finiteCap77 66 prefix12_66)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_67Ok : PLift (prefix12_67 = nextPrefixes 10 finiteCap77 66 prefix12_66) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_68 : List PrefixState := eval% (nextPrefixes 10 finiteCap76 67 prefix12_67)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_68Ok : PLift (prefix12_68 = nextPrefixes 10 finiteCap76 67 prefix12_67) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_69 : List PrefixState := eval% (nextPrefixes 10 finiteCap75 68 prefix12_68)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_69Ok : PLift (prefix12_69 = nextPrefixes 10 finiteCap75 68 prefix12_68) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_70 : List PrefixState := eval% (nextPrefixes 10 finiteCap74 69 prefix12_69)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_70Ok : PLift (prefix12_70 = nextPrefixes 10 finiteCap74 69 prefix12_69) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_71 : List PrefixState := eval% (nextPrefixes 10 finiteCap73 70 prefix12_70)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_71Ok : PLift (prefix12_71 = nextPrefixes 10 finiteCap73 70 prefix12_70) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_72 : List PrefixState := eval% (nextPrefixes 10 finiteCap72 71 prefix12_71)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_72Ok : PLift (prefix12_72 = nextPrefixes 10 finiteCap72 71 prefix12_71) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_73 : List PrefixState := eval% (nextPrefixes 10 finiteCap71 72 prefix12_72)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_73Ok : PLift (prefix12_73 = nextPrefixes 10 finiteCap71 72 prefix12_72) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_74 : List PrefixState := eval% (nextPrefixes 10 finiteCap70 73 prefix12_73)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_74Ok : PLift (prefix12_74 = nextPrefixes 10 finiteCap70 73 prefix12_73) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_75 : List PrefixState := eval% (nextPrefixes 10 finiteCap69 74 prefix12_74)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_75Ok : PLift (prefix12_75 = nextPrefixes 10 finiteCap69 74 prefix12_74) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_76 : List PrefixState := eval% (nextPrefixes 10 finiteCap68 75 prefix12_75)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_76Ok : PLift (prefix12_76 = nextPrefixes 10 finiteCap68 75 prefix12_75) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_77 : List PrefixState := eval% (nextPrefixes 10 finiteCap67 76 prefix12_76)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_77Ok : PLift (prefix12_77 = nextPrefixes 10 finiteCap67 76 prefix12_76) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_78 : List PrefixState := eval% (nextPrefixes 10 finiteCap66 77 prefix12_77)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_78Ok : PLift (prefix12_78 = nextPrefixes 10 finiteCap66 77 prefix12_77) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_79 : List PrefixState := eval% (nextPrefixes 10 finiteCap65 78 prefix12_78)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_79Ok : PLift (prefix12_79 = nextPrefixes 10 finiteCap65 78 prefix12_78) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_80 : List PrefixState := eval% (nextPrefixes 10 finiteCap64 79 prefix12_79)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_80Ok : PLift (prefix12_80 = nextPrefixes 10 finiteCap64 79 prefix12_79) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_81 : List PrefixState := eval% (nextPrefixes 10 finiteCap63 80 prefix12_80)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_81Ok : PLift (prefix12_81 = nextPrefixes 10 finiteCap63 80 prefix12_80) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_82 : List PrefixState := eval% (nextPrefixes 10 finiteCap62 81 prefix12_81)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_82Ok : PLift (prefix12_82 = nextPrefixes 10 finiteCap62 81 prefix12_81) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_83 : List PrefixState := eval% (nextPrefixes 10 finiteCap61 82 prefix12_82)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_83Ok : PLift (prefix12_83 = nextPrefixes 10 finiteCap61 82 prefix12_82) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_84 : List PrefixState := eval% (nextPrefixes 10 finiteCap60 83 prefix12_83)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_84Ok : PLift (prefix12_84 = nextPrefixes 10 finiteCap60 83 prefix12_83) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_85 : List PrefixState := eval% (nextPrefixes 10 finiteCap59 84 prefix12_84)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_85Ok : PLift (prefix12_85 = nextPrefixes 10 finiteCap59 84 prefix12_84) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_86 : List PrefixState := eval% (nextPrefixes 10 finiteCap58 85 prefix12_85)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_86Ok : PLift (prefix12_86 = nextPrefixes 10 finiteCap58 85 prefix12_85) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_87 : List PrefixState := eval% (nextPrefixes 10 finiteCap57 86 prefix12_86)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_87Ok : PLift (prefix12_87 = nextPrefixes 10 finiteCap57 86 prefix12_86) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_88 : List PrefixState := eval% (nextPrefixes 10 finiteCap56 87 prefix12_87)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_88Ok : PLift (prefix12_88 = nextPrefixes 10 finiteCap56 87 prefix12_87) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_89 : List PrefixState := eval% (nextPrefixes 10 finiteCap55 88 prefix12_88)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_89Ok : PLift (prefix12_89 = nextPrefixes 10 finiteCap55 88 prefix12_88) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_90 : List PrefixState := eval% (nextPrefixes 10 finiteCap54 89 prefix12_89)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_90Ok : PLift (prefix12_90 = nextPrefixes 10 finiteCap54 89 prefix12_89) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_91 : List PrefixState := eval% (nextPrefixes 10 finiteCap53 90 prefix12_90)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_91Ok : PLift (prefix12_91 = nextPrefixes 10 finiteCap53 90 prefix12_90) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_92 : List PrefixState := eval% (nextPrefixes 10 finiteCap52 91 prefix12_91)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_92Ok : PLift (prefix12_92 = nextPrefixes 10 finiteCap52 91 prefix12_91) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_93 : List PrefixState := eval% (nextPrefixes 10 finiteCap51 92 prefix12_92)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_93Ok : PLift (prefix12_93 = nextPrefixes 10 finiteCap51 92 prefix12_92) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_94 : List PrefixState := eval% (nextPrefixes 10 finiteCap50 93 prefix12_93)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_94Ok : PLift (prefix12_94 = nextPrefixes 10 finiteCap50 93 prefix12_93) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_95 : List PrefixState := eval% (nextPrefixes 10 finiteCap49 94 prefix12_94)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_95Ok : PLift (prefix12_95 = nextPrefixes 10 finiteCap49 94 prefix12_94) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_96 : List PrefixState := eval% (nextPrefixes 10 finiteCap48 95 prefix12_95)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_96Ok : PLift (prefix12_96 = nextPrefixes 10 finiteCap48 95 prefix12_95) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_97 : List PrefixState := eval% (nextPrefixes 10 finiteCap47 96 prefix12_96)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_97Ok : PLift (prefix12_97 = nextPrefixes 10 finiteCap47 96 prefix12_96) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_98 : List PrefixState := eval% (nextPrefixes 10 finiteCap46 97 prefix12_97)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_98Ok : PLift (prefix12_98 = nextPrefixes 10 finiteCap46 97 prefix12_97) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_99 : List PrefixState := eval% (nextPrefixes 10 finiteCap45 98 prefix12_98)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_99Ok : PLift (prefix12_99 = nextPrefixes 10 finiteCap45 98 prefix12_98) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_100 : List PrefixState := eval% (nextPrefixes 10 finiteCap44 99 prefix12_99)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_100Ok : PLift (prefix12_100 = nextPrefixes 10 finiteCap44 99 prefix12_99) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_101 : List PrefixState := eval% (nextPrefixes 10 finiteCap43 100 prefix12_100)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_101Ok : PLift (prefix12_101 = nextPrefixes 10 finiteCap43 100 prefix12_100) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_102 : List PrefixState := eval% (nextPrefixes 10 finiteCap42 101 prefix12_101)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_102Ok : PLift (prefix12_102 = nextPrefixes 10 finiteCap42 101 prefix12_101) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_103 : List PrefixState := eval% (nextPrefixes 10 finiteCap41 102 prefix12_102)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_103Ok : PLift (prefix12_103 = nextPrefixes 10 finiteCap41 102 prefix12_102) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_104 : List PrefixState := eval% (nextPrefixes 10 finiteCap40 103 prefix12_103)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_104Ok : PLift (prefix12_104 = nextPrefixes 10 finiteCap40 103 prefix12_103) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_105 : List PrefixState := eval% (nextPrefixes 10 finiteCap39 104 prefix12_104)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_105Ok : PLift (prefix12_105 = nextPrefixes 10 finiteCap39 104 prefix12_104) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_106 : List PrefixState := eval% (nextPrefixes 10 finiteCap38 105 prefix12_105)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_106Ok : PLift (prefix12_106 = nextPrefixes 10 finiteCap38 105 prefix12_105) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_107 : List PrefixState := eval% (nextPrefixes 10 finiteCap37 106 prefix12_106)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_107Ok : PLift (prefix12_107 = nextPrefixes 10 finiteCap37 106 prefix12_106) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_108 : List PrefixState := eval% (nextPrefixes 10 finiteCap36 107 prefix12_107)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_108Ok : PLift (prefix12_108 = nextPrefixes 10 finiteCap36 107 prefix12_107) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_109 : List PrefixState := eval% (nextPrefixes 10 finiteCap35 108 prefix12_108)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_109Ok : PLift (prefix12_109 = nextPrefixes 10 finiteCap35 108 prefix12_108) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_110 : List PrefixState := eval% (nextPrefixes 10 finiteCap34 109 prefix12_109)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_110Ok : PLift (prefix12_110 = nextPrefixes 10 finiteCap34 109 prefix12_109) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_111 : List PrefixState := eval% (nextPrefixes 10 finiteCap33 110 prefix12_110)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_111Ok : PLift (prefix12_111 = nextPrefixes 10 finiteCap33 110 prefix12_110) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_112 : List PrefixState := eval% (nextPrefixes 10 finiteCap32 111 prefix12_111)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_112Ok : PLift (prefix12_112 = nextPrefixes 10 finiteCap32 111 prefix12_111) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_113 : List PrefixState := eval% (nextPrefixes 10 finiteCap31 112 prefix12_112)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_113Ok : PLift (prefix12_113 = nextPrefixes 10 finiteCap31 112 prefix12_112) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_114 : List PrefixState := eval% (nextPrefixes 10 finiteCap30 113 prefix12_113)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_114Ok : PLift (prefix12_114 = nextPrefixes 10 finiteCap30 113 prefix12_113) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_115 : List PrefixState := eval% (nextPrefixes 10 finiteCap29 114 prefix12_114)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_115Ok : PLift (prefix12_115 = nextPrefixes 10 finiteCap29 114 prefix12_114) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_116 : List PrefixState := eval% (nextPrefixes 10 finiteCap28 115 prefix12_115)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_116Ok : PLift (prefix12_116 = nextPrefixes 10 finiteCap28 115 prefix12_115) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_117 : List PrefixState := eval% (nextPrefixes 10 finiteCap27 116 prefix12_116)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_117Ok : PLift (prefix12_117 = nextPrefixes 10 finiteCap27 116 prefix12_116) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_118 : List PrefixState := eval% (nextPrefixes 10 finiteCap26 117 prefix12_117)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_118Ok : PLift (prefix12_118 = nextPrefixes 10 finiteCap26 117 prefix12_117) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_119 : List PrefixState := eval% (nextPrefixes 10 finiteCap25 118 prefix12_118)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_119Ok : PLift (prefix12_119 = nextPrefixes 10 finiteCap25 118 prefix12_118) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_120 : List PrefixState := eval% (nextPrefixes 10 finiteCap24 119 prefix12_119)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_120Ok : PLift (prefix12_120 = nextPrefixes 10 finiteCap24 119 prefix12_119) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_121 : List PrefixState := eval% (nextPrefixes 10 finiteCap23 120 prefix12_120)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_121Ok : PLift (prefix12_121 = nextPrefixes 10 finiteCap23 120 prefix12_120) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_122 : List PrefixState := eval% (nextPrefixes 10 finiteCap22 121 prefix12_121)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_122Ok : PLift (prefix12_122 = nextPrefixes 10 finiteCap22 121 prefix12_121) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_123 : List PrefixState := eval% (nextPrefixes 10 finiteCap21 122 prefix12_122)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_123Ok : PLift (prefix12_123 = nextPrefixes 10 finiteCap21 122 prefix12_122) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_124 : List PrefixState := eval% (nextPrefixes 10 finiteCap20 123 prefix12_123)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_124Ok : PLift (prefix12_124 = nextPrefixes 10 finiteCap20 123 prefix12_123) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_125 : List PrefixState := eval% (nextPrefixes 10 finiteCap19 124 prefix12_124)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_125Ok : PLift (prefix12_125 = nextPrefixes 10 finiteCap19 124 prefix12_124) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_126 : List PrefixState := eval% (nextPrefixes 10 finiteCap18 125 prefix12_125)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_126Ok : PLift (prefix12_126 = nextPrefixes 10 finiteCap18 125 prefix12_125) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_127 : List PrefixState := eval% (nextPrefixes 10 finiteCap17 126 prefix12_126)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_127Ok : PLift (prefix12_127 = nextPrefixes 10 finiteCap17 126 prefix12_126) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_128 : List PrefixState := eval% (nextPrefixes 10 finiteCap16 127 prefix12_127)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_128Ok : PLift (prefix12_128 = nextPrefixes 10 finiteCap16 127 prefix12_127) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_129 : List PrefixState := eval% (nextPrefixes 10 finiteCap15 128 prefix12_128)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_129Ok : PLift (prefix12_129 = nextPrefixes 10 finiteCap15 128 prefix12_128) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_130 : List PrefixState := eval% (nextPrefixes 10 finiteCap14 129 prefix12_129)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_130Ok : PLift (prefix12_130 = nextPrefixes 10 finiteCap14 129 prefix12_129) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_131 : List PrefixState := eval% (nextPrefixes 10 finiteCap13 130 prefix12_130)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_131Ok : PLift (prefix12_131 = nextPrefixes 10 finiteCap13 130 prefix12_130) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_132 : List PrefixState := eval% (nextPrefixes 10 finiteCap12 131 prefix12_131)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_132Ok : PLift (prefix12_132 = nextPrefixes 10 finiteCap12 131 prefix12_131) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_133 : List PrefixState := eval% (nextPrefixes 10 finiteCap11 132 prefix12_132)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_133Ok : PLift (prefix12_133 = nextPrefixes 10 finiteCap11 132 prefix12_132) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_134 : List PrefixState := eval% (nextPrefixes 10 finiteCap10 133 prefix12_133)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_134Ok : PLift (prefix12_134 = nextPrefixes 10 finiteCap10 133 prefix12_133) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_135 : List PrefixState := eval% (nextPrefixes 10 finiteCap9 134 prefix12_134)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_135Ok : PLift (prefix12_135 = nextPrefixes 10 finiteCap9 134 prefix12_134) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_136 : List PrefixState := eval% (nextPrefixes 10 finiteCap8 135 prefix12_135)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_136Ok : PLift (prefix12_136 = nextPrefixes 10 finiteCap8 135 prefix12_135) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_137 : List PrefixState := eval% (nextPrefixes 10 finiteCap7 136 prefix12_136)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_137Ok : PLift (prefix12_137 = nextPrefixes 10 finiteCap7 136 prefix12_136) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_138 : List PrefixState := eval% (nextPrefixes 10 finiteCap6 137 prefix12_137)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_138Ok : PLift (prefix12_138 = nextPrefixes 10 finiteCap6 137 prefix12_137) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_139 : List PrefixState := eval% (nextPrefixes 10 finiteCap5 138 prefix12_138)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_139Ok : PLift (prefix12_139 = nextPrefixes 10 finiteCap5 138 prefix12_138) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_140 : List PrefixState := eval% (nextPrefixes 10 finiteCap4 139 prefix12_139)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_140Ok : PLift (prefix12_140 = nextPrefixes 10 finiteCap4 139 prefix12_139) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_141 : List PrefixState := eval% (nextPrefixes 10 finiteCap3 140 prefix12_140)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_141Ok : PLift (prefix12_141 = nextPrefixes 10 finiteCap3 140 prefix12_140) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_142 : List PrefixState := eval% (nextPrefixes 10 finiteCap2 141 prefix12_141)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_142Ok : PLift (prefix12_142 = nextPrefixes 10 finiteCap2 141 prefix12_141) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_143 : List PrefixState := eval% (nextPrefixes 10 finiteCap1 142 prefix12_142)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_143Ok : PLift (prefix12_143 = nextPrefixes 10 finiteCap1 142 prefix12_142) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
def prefix12_144 : List PrefixState := eval% (nextPrefixes 10 finiteCap0 143 prefix12_143)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_144Ok : PLift (prefix12_144 = nextPrefixes 10 finiteCap0 143 prefix12_143) := ⟨by decide +kernel⟩

def prefix12_table (k : ℕ) : List PrefixState := (if k < 72 then (if k < 36 then (if k < 18 then (if k < 9 then (if k < 4 then (if k < 2 then (if k < 1 then prefix12_0 else prefix12_1) else (if k < 3 then prefix12_2 else prefix12_3)) else (if k < 6 then (if k < 5 then prefix12_4 else prefix12_5) else (if k < 7 then prefix12_6 else (if k < 8 then prefix12_7 else prefix12_8)))) else (if k < 13 then (if k < 11 then (if k < 10 then prefix12_9 else prefix12_10) else (if k < 12 then prefix12_11 else prefix12_12)) else (if k < 15 then (if k < 14 then prefix12_13 else prefix12_14) else (if k < 16 then prefix12_15 else (if k < 17 then prefix12_16 else prefix12_17))))) else (if k < 27 then (if k < 22 then (if k < 20 then (if k < 19 then prefix12_18 else prefix12_19) else (if k < 21 then prefix12_20 else prefix12_21)) else (if k < 24 then (if k < 23 then prefix12_22 else prefix12_23) else (if k < 25 then prefix12_24 else (if k < 26 then prefix12_25 else prefix12_26)))) else (if k < 31 then (if k < 29 then (if k < 28 then prefix12_27 else prefix12_28) else (if k < 30 then prefix12_29 else prefix12_30)) else (if k < 33 then (if k < 32 then prefix12_31 else prefix12_32) else (if k < 34 then prefix12_33 else (if k < 35 then prefix12_34 else prefix12_35)))))) else (if k < 54 then (if k < 45 then (if k < 40 then (if k < 38 then (if k < 37 then prefix12_36 else prefix12_37) else (if k < 39 then prefix12_38 else prefix12_39)) else (if k < 42 then (if k < 41 then prefix12_40 else prefix12_41) else (if k < 43 then prefix12_42 else (if k < 44 then prefix12_43 else prefix12_44)))) else (if k < 49 then (if k < 47 then (if k < 46 then prefix12_45 else prefix12_46) else (if k < 48 then prefix12_47 else prefix12_48)) else (if k < 51 then (if k < 50 then prefix12_49 else prefix12_50) else (if k < 52 then prefix12_51 else (if k < 53 then prefix12_52 else prefix12_53))))) else (if k < 63 then (if k < 58 then (if k < 56 then (if k < 55 then prefix12_54 else prefix12_55) else (if k < 57 then prefix12_56 else prefix12_57)) else (if k < 60 then (if k < 59 then prefix12_58 else prefix12_59) else (if k < 61 then prefix12_60 else (if k < 62 then prefix12_61 else prefix12_62)))) else (if k < 67 then (if k < 65 then (if k < 64 then prefix12_63 else prefix12_64) else (if k < 66 then prefix12_65 else prefix12_66)) else (if k < 69 then (if k < 68 then prefix12_67 else prefix12_68) else (if k < 70 then prefix12_69 else (if k < 71 then prefix12_70 else prefix12_71))))))) else (if k < 108 then (if k < 90 then (if k < 81 then (if k < 76 then (if k < 74 then (if k < 73 then prefix12_72 else prefix12_73) else (if k < 75 then prefix12_74 else prefix12_75)) else (if k < 78 then (if k < 77 then prefix12_76 else prefix12_77) else (if k < 79 then prefix12_78 else (if k < 80 then prefix12_79 else prefix12_80)))) else (if k < 85 then (if k < 83 then (if k < 82 then prefix12_81 else prefix12_82) else (if k < 84 then prefix12_83 else prefix12_84)) else (if k < 87 then (if k < 86 then prefix12_85 else prefix12_86) else (if k < 88 then prefix12_87 else (if k < 89 then prefix12_88 else prefix12_89))))) else (if k < 99 then (if k < 94 then (if k < 92 then (if k < 91 then prefix12_90 else prefix12_91) else (if k < 93 then prefix12_92 else prefix12_93)) else (if k < 96 then (if k < 95 then prefix12_94 else prefix12_95) else (if k < 97 then prefix12_96 else (if k < 98 then prefix12_97 else prefix12_98)))) else (if k < 103 then (if k < 101 then (if k < 100 then prefix12_99 else prefix12_100) else (if k < 102 then prefix12_101 else prefix12_102)) else (if k < 105 then (if k < 104 then prefix12_103 else prefix12_104) else (if k < 106 then prefix12_105 else (if k < 107 then prefix12_106 else prefix12_107)))))) else (if k < 126 then (if k < 117 then (if k < 112 then (if k < 110 then (if k < 109 then prefix12_108 else prefix12_109) else (if k < 111 then prefix12_110 else prefix12_111)) else (if k < 114 then (if k < 113 then prefix12_112 else prefix12_113) else (if k < 115 then prefix12_114 else (if k < 116 then prefix12_115 else prefix12_116)))) else (if k < 121 then (if k < 119 then (if k < 118 then prefix12_117 else prefix12_118) else (if k < 120 then prefix12_119 else prefix12_120)) else (if k < 123 then (if k < 122 then prefix12_121 else prefix12_122) else (if k < 124 then prefix12_123 else (if k < 125 then prefix12_124 else prefix12_125))))) else (if k < 135 then (if k < 130 then (if k < 128 then (if k < 127 then prefix12_126 else prefix12_127) else (if k < 129 then prefix12_128 else prefix12_129)) else (if k < 132 then (if k < 131 then prefix12_130 else prefix12_131) else (if k < 133 then prefix12_132 else (if k < 134 then prefix12_133 else prefix12_134)))) else (if k < 140 then (if k < 137 then (if k < 136 then prefix12_135 else prefix12_136) else (if k < 138 then prefix12_137 else (if k < 139 then prefix12_138 else prefix12_139))) else (if k < 142 then (if k < 141 then prefix12_140 else prefix12_141) else (if k < 143 then prefix12_142 else (if k < 144 then prefix12_143 else prefix12_144))))))))

theorem prefix12_step (k : ℕ) (hk : k < 144) :
    prefix12_table (k+1) = nextPrefixes 10 (finiteGridFrames 12 (k+1)) k (prefix12_table k) := by
  by_cases hsplit72 : k < 72
  · by_cases hsplit36 : k < 36
    · by_cases hsplit18 : k < 18
      · by_cases hsplit9 : k < 9
        · by_cases hsplit4 : k < 4
          · by_cases hsplit2 : k < 2
            · by_cases hsplit1 : k < 1
              · have hq : k = 0 := by omega
                subst k
                exact prefix12_1Ok.down
              · have hq : k = 1 := by omega
                subst k
                exact prefix12_2Ok.down
            · by_cases hsplit3 : k < 3
              · have hq : k = 2 := by omega
                subst k
                exact prefix12_3Ok.down
              · have hq : k = 3 := by omega
                subst k
                exact prefix12_4Ok.down
          · by_cases hsplit6 : k < 6
            · by_cases hsplit5 : k < 5
              · have hq : k = 4 := by omega
                subst k
                exact prefix12_5Ok.down
              · have hq : k = 5 := by omega
                subst k
                exact prefix12_6Ok.down
            · by_cases hsplit7 : k < 7
              · have hq : k = 6 := by omega
                subst k
                exact prefix12_7Ok.down
              · by_cases hsplit8 : k < 8
                · have hq : k = 7 := by omega
                  subst k
                  exact prefix12_8Ok.down
                · have hq : k = 8 := by omega
                  subst k
                  exact prefix12_9Ok.down
        · by_cases hsplit13 : k < 13
          · by_cases hsplit11 : k < 11
            · by_cases hsplit10 : k < 10
              · have hq : k = 9 := by omega
                subst k
                exact prefix12_10Ok.down
              · have hq : k = 10 := by omega
                subst k
                exact prefix12_11Ok.down
            · by_cases hsplit12 : k < 12
              · have hq : k = 11 := by omega
                subst k
                exact prefix12_12Ok.down
              · have hq : k = 12 := by omega
                subst k
                exact prefix12_13Ok.down
          · by_cases hsplit15 : k < 15
            · by_cases hsplit14 : k < 14
              · have hq : k = 13 := by omega
                subst k
                exact prefix12_14Ok.down
              · have hq : k = 14 := by omega
                subst k
                exact prefix12_15Ok.down
            · by_cases hsplit16 : k < 16
              · have hq : k = 15 := by omega
                subst k
                exact prefix12_16Ok.down
              · by_cases hsplit17 : k < 17
                · have hq : k = 16 := by omega
                  subst k
                  exact prefix12_17Ok.down
                · have hq : k = 17 := by omega
                  subst k
                  exact prefix12_18Ok.down
      · by_cases hsplit27 : k < 27
        · by_cases hsplit22 : k < 22
          · by_cases hsplit20 : k < 20
            · by_cases hsplit19 : k < 19
              · have hq : k = 18 := by omega
                subst k
                exact prefix12_19Ok.down
              · have hq : k = 19 := by omega
                subst k
                exact prefix12_20Ok.down
            · by_cases hsplit21 : k < 21
              · have hq : k = 20 := by omega
                subst k
                exact prefix12_21Ok.down
              · have hq : k = 21 := by omega
                subst k
                exact prefix12_22Ok.down
          · by_cases hsplit24 : k < 24
            · by_cases hsplit23 : k < 23
              · have hq : k = 22 := by omega
                subst k
                exact prefix12_23Ok.down
              · have hq : k = 23 := by omega
                subst k
                exact prefix12_24Ok.down
            · by_cases hsplit25 : k < 25
              · have hq : k = 24 := by omega
                subst k
                exact prefix12_25Ok.down
              · by_cases hsplit26 : k < 26
                · have hq : k = 25 := by omega
                  subst k
                  exact prefix12_26Ok.down
                · have hq : k = 26 := by omega
                  subst k
                  exact prefix12_27Ok.down
        · by_cases hsplit31 : k < 31
          · by_cases hsplit29 : k < 29
            · by_cases hsplit28 : k < 28
              · have hq : k = 27 := by omega
                subst k
                exact prefix12_28Ok.down
              · have hq : k = 28 := by omega
                subst k
                exact prefix12_29Ok.down
            · by_cases hsplit30 : k < 30
              · have hq : k = 29 := by omega
                subst k
                exact prefix12_30Ok.down
              · have hq : k = 30 := by omega
                subst k
                exact prefix12_31Ok.down
          · by_cases hsplit33 : k < 33
            · by_cases hsplit32 : k < 32
              · have hq : k = 31 := by omega
                subst k
                exact prefix12_32Ok.down
              · have hq : k = 32 := by omega
                subst k
                exact prefix12_33Ok.down
            · by_cases hsplit34 : k < 34
              · have hq : k = 33 := by omega
                subst k
                exact prefix12_34Ok.down
              · by_cases hsplit35 : k < 35
                · have hq : k = 34 := by omega
                  subst k
                  exact prefix12_35Ok.down
                · have hq : k = 35 := by omega
                  subst k
                  exact prefix12_36Ok.down
    · by_cases hsplit54 : k < 54
      · by_cases hsplit45 : k < 45
        · by_cases hsplit40 : k < 40
          · by_cases hsplit38 : k < 38
            · by_cases hsplit37 : k < 37
              · have hq : k = 36 := by omega
                subst k
                exact prefix12_37Ok.down
              · have hq : k = 37 := by omega
                subst k
                exact prefix12_38Ok.down
            · by_cases hsplit39 : k < 39
              · have hq : k = 38 := by omega
                subst k
                exact prefix12_39Ok.down
              · have hq : k = 39 := by omega
                subst k
                exact prefix12_40Ok.down
          · by_cases hsplit42 : k < 42
            · by_cases hsplit41 : k < 41
              · have hq : k = 40 := by omega
                subst k
                exact prefix12_41Ok.down
              · have hq : k = 41 := by omega
                subst k
                exact prefix12_42Ok.down
            · by_cases hsplit43 : k < 43
              · have hq : k = 42 := by omega
                subst k
                exact prefix12_43Ok.down
              · by_cases hsplit44 : k < 44
                · have hq : k = 43 := by omega
                  subst k
                  exact prefix12_44Ok.down
                · have hq : k = 44 := by omega
                  subst k
                  exact prefix12_45Ok.down
        · by_cases hsplit49 : k < 49
          · by_cases hsplit47 : k < 47
            · by_cases hsplit46 : k < 46
              · have hq : k = 45 := by omega
                subst k
                exact prefix12_46Ok.down
              · have hq : k = 46 := by omega
                subst k
                exact prefix12_47Ok.down
            · by_cases hsplit48 : k < 48
              · have hq : k = 47 := by omega
                subst k
                exact prefix12_48Ok.down
              · have hq : k = 48 := by omega
                subst k
                exact prefix12_49Ok.down
          · by_cases hsplit51 : k < 51
            · by_cases hsplit50 : k < 50
              · have hq : k = 49 := by omega
                subst k
                exact prefix12_50Ok.down
              · have hq : k = 50 := by omega
                subst k
                exact prefix12_51Ok.down
            · by_cases hsplit52 : k < 52
              · have hq : k = 51 := by omega
                subst k
                exact prefix12_52Ok.down
              · by_cases hsplit53 : k < 53
                · have hq : k = 52 := by omega
                  subst k
                  exact prefix12_53Ok.down
                · have hq : k = 53 := by omega
                  subst k
                  exact prefix12_54Ok.down
      · by_cases hsplit63 : k < 63
        · by_cases hsplit58 : k < 58
          · by_cases hsplit56 : k < 56
            · by_cases hsplit55 : k < 55
              · have hq : k = 54 := by omega
                subst k
                exact prefix12_55Ok.down
              · have hq : k = 55 := by omega
                subst k
                exact prefix12_56Ok.down
            · by_cases hsplit57 : k < 57
              · have hq : k = 56 := by omega
                subst k
                exact prefix12_57Ok.down
              · have hq : k = 57 := by omega
                subst k
                exact prefix12_58Ok.down
          · by_cases hsplit60 : k < 60
            · by_cases hsplit59 : k < 59
              · have hq : k = 58 := by omega
                subst k
                exact prefix12_59Ok.down
              · have hq : k = 59 := by omega
                subst k
                exact prefix12_60Ok.down
            · by_cases hsplit61 : k < 61
              · have hq : k = 60 := by omega
                subst k
                exact prefix12_61Ok.down
              · by_cases hsplit62 : k < 62
                · have hq : k = 61 := by omega
                  subst k
                  exact prefix12_62Ok.down
                · have hq : k = 62 := by omega
                  subst k
                  exact prefix12_63Ok.down
        · by_cases hsplit67 : k < 67
          · by_cases hsplit65 : k < 65
            · by_cases hsplit64 : k < 64
              · have hq : k = 63 := by omega
                subst k
                exact prefix12_64Ok.down
              · have hq : k = 64 := by omega
                subst k
                exact prefix12_65Ok.down
            · by_cases hsplit66 : k < 66
              · have hq : k = 65 := by omega
                subst k
                exact prefix12_66Ok.down
              · have hq : k = 66 := by omega
                subst k
                exact prefix12_67Ok.down
          · by_cases hsplit69 : k < 69
            · by_cases hsplit68 : k < 68
              · have hq : k = 67 := by omega
                subst k
                exact prefix12_68Ok.down
              · have hq : k = 68 := by omega
                subst k
                exact prefix12_69Ok.down
            · by_cases hsplit70 : k < 70
              · have hq : k = 69 := by omega
                subst k
                exact prefix12_70Ok.down
              · by_cases hsplit71 : k < 71
                · have hq : k = 70 := by omega
                  subst k
                  exact prefix12_71Ok.down
                · have hq : k = 71 := by omega
                  subst k
                  exact prefix12_72Ok.down
  · by_cases hsplit108 : k < 108
    · by_cases hsplit90 : k < 90
      · by_cases hsplit81 : k < 81
        · by_cases hsplit76 : k < 76
          · by_cases hsplit74 : k < 74
            · by_cases hsplit73 : k < 73
              · have hq : k = 72 := by omega
                subst k
                exact prefix12_73Ok.down
              · have hq : k = 73 := by omega
                subst k
                exact prefix12_74Ok.down
            · by_cases hsplit75 : k < 75
              · have hq : k = 74 := by omega
                subst k
                exact prefix12_75Ok.down
              · have hq : k = 75 := by omega
                subst k
                exact prefix12_76Ok.down
          · by_cases hsplit78 : k < 78
            · by_cases hsplit77 : k < 77
              · have hq : k = 76 := by omega
                subst k
                exact prefix12_77Ok.down
              · have hq : k = 77 := by omega
                subst k
                exact prefix12_78Ok.down
            · by_cases hsplit79 : k < 79
              · have hq : k = 78 := by omega
                subst k
                exact prefix12_79Ok.down
              · by_cases hsplit80 : k < 80
                · have hq : k = 79 := by omega
                  subst k
                  exact prefix12_80Ok.down
                · have hq : k = 80 := by omega
                  subst k
                  exact prefix12_81Ok.down
        · by_cases hsplit85 : k < 85
          · by_cases hsplit83 : k < 83
            · by_cases hsplit82 : k < 82
              · have hq : k = 81 := by omega
                subst k
                exact prefix12_82Ok.down
              · have hq : k = 82 := by omega
                subst k
                exact prefix12_83Ok.down
            · by_cases hsplit84 : k < 84
              · have hq : k = 83 := by omega
                subst k
                exact prefix12_84Ok.down
              · have hq : k = 84 := by omega
                subst k
                exact prefix12_85Ok.down
          · by_cases hsplit87 : k < 87
            · by_cases hsplit86 : k < 86
              · have hq : k = 85 := by omega
                subst k
                exact prefix12_86Ok.down
              · have hq : k = 86 := by omega
                subst k
                exact prefix12_87Ok.down
            · by_cases hsplit88 : k < 88
              · have hq : k = 87 := by omega
                subst k
                exact prefix12_88Ok.down
              · by_cases hsplit89 : k < 89
                · have hq : k = 88 := by omega
                  subst k
                  exact prefix12_89Ok.down
                · have hq : k = 89 := by omega
                  subst k
                  exact prefix12_90Ok.down
      · by_cases hsplit99 : k < 99
        · by_cases hsplit94 : k < 94
          · by_cases hsplit92 : k < 92
            · by_cases hsplit91 : k < 91
              · have hq : k = 90 := by omega
                subst k
                exact prefix12_91Ok.down
              · have hq : k = 91 := by omega
                subst k
                exact prefix12_92Ok.down
            · by_cases hsplit93 : k < 93
              · have hq : k = 92 := by omega
                subst k
                exact prefix12_93Ok.down
              · have hq : k = 93 := by omega
                subst k
                exact prefix12_94Ok.down
          · by_cases hsplit96 : k < 96
            · by_cases hsplit95 : k < 95
              · have hq : k = 94 := by omega
                subst k
                exact prefix12_95Ok.down
              · have hq : k = 95 := by omega
                subst k
                exact prefix12_96Ok.down
            · by_cases hsplit97 : k < 97
              · have hq : k = 96 := by omega
                subst k
                exact prefix12_97Ok.down
              · by_cases hsplit98 : k < 98
                · have hq : k = 97 := by omega
                  subst k
                  exact prefix12_98Ok.down
                · have hq : k = 98 := by omega
                  subst k
                  exact prefix12_99Ok.down
        · by_cases hsplit103 : k < 103
          · by_cases hsplit101 : k < 101
            · by_cases hsplit100 : k < 100
              · have hq : k = 99 := by omega
                subst k
                exact prefix12_100Ok.down
              · have hq : k = 100 := by omega
                subst k
                exact prefix12_101Ok.down
            · by_cases hsplit102 : k < 102
              · have hq : k = 101 := by omega
                subst k
                exact prefix12_102Ok.down
              · have hq : k = 102 := by omega
                subst k
                exact prefix12_103Ok.down
          · by_cases hsplit105 : k < 105
            · by_cases hsplit104 : k < 104
              · have hq : k = 103 := by omega
                subst k
                exact prefix12_104Ok.down
              · have hq : k = 104 := by omega
                subst k
                exact prefix12_105Ok.down
            · by_cases hsplit106 : k < 106
              · have hq : k = 105 := by omega
                subst k
                exact prefix12_106Ok.down
              · by_cases hsplit107 : k < 107
                · have hq : k = 106 := by omega
                  subst k
                  exact prefix12_107Ok.down
                · have hq : k = 107 := by omega
                  subst k
                  exact prefix12_108Ok.down
    · by_cases hsplit126 : k < 126
      · by_cases hsplit117 : k < 117
        · by_cases hsplit112 : k < 112
          · by_cases hsplit110 : k < 110
            · by_cases hsplit109 : k < 109
              · have hq : k = 108 := by omega
                subst k
                exact prefix12_109Ok.down
              · have hq : k = 109 := by omega
                subst k
                exact prefix12_110Ok.down
            · by_cases hsplit111 : k < 111
              · have hq : k = 110 := by omega
                subst k
                exact prefix12_111Ok.down
              · have hq : k = 111 := by omega
                subst k
                exact prefix12_112Ok.down
          · by_cases hsplit114 : k < 114
            · by_cases hsplit113 : k < 113
              · have hq : k = 112 := by omega
                subst k
                exact prefix12_113Ok.down
              · have hq : k = 113 := by omega
                subst k
                exact prefix12_114Ok.down
            · by_cases hsplit115 : k < 115
              · have hq : k = 114 := by omega
                subst k
                exact prefix12_115Ok.down
              · by_cases hsplit116 : k < 116
                · have hq : k = 115 := by omega
                  subst k
                  exact prefix12_116Ok.down
                · have hq : k = 116 := by omega
                  subst k
                  exact prefix12_117Ok.down
        · by_cases hsplit121 : k < 121
          · by_cases hsplit119 : k < 119
            · by_cases hsplit118 : k < 118
              · have hq : k = 117 := by omega
                subst k
                exact prefix12_118Ok.down
              · have hq : k = 118 := by omega
                subst k
                exact prefix12_119Ok.down
            · by_cases hsplit120 : k < 120
              · have hq : k = 119 := by omega
                subst k
                exact prefix12_120Ok.down
              · have hq : k = 120 := by omega
                subst k
                exact prefix12_121Ok.down
          · by_cases hsplit123 : k < 123
            · by_cases hsplit122 : k < 122
              · have hq : k = 121 := by omega
                subst k
                exact prefix12_122Ok.down
              · have hq : k = 122 := by omega
                subst k
                exact prefix12_123Ok.down
            · by_cases hsplit124 : k < 124
              · have hq : k = 123 := by omega
                subst k
                exact prefix12_124Ok.down
              · by_cases hsplit125 : k < 125
                · have hq : k = 124 := by omega
                  subst k
                  exact prefix12_125Ok.down
                · have hq : k = 125 := by omega
                  subst k
                  exact prefix12_126Ok.down
      · by_cases hsplit135 : k < 135
        · by_cases hsplit130 : k < 130
          · by_cases hsplit128 : k < 128
            · by_cases hsplit127 : k < 127
              · have hq : k = 126 := by omega
                subst k
                exact prefix12_127Ok.down
              · have hq : k = 127 := by omega
                subst k
                exact prefix12_128Ok.down
            · by_cases hsplit129 : k < 129
              · have hq : k = 128 := by omega
                subst k
                exact prefix12_129Ok.down
              · have hq : k = 129 := by omega
                subst k
                exact prefix12_130Ok.down
          · by_cases hsplit132 : k < 132
            · by_cases hsplit131 : k < 131
              · have hq : k = 130 := by omega
                subst k
                exact prefix12_131Ok.down
              · have hq : k = 131 := by omega
                subst k
                exact prefix12_132Ok.down
            · by_cases hsplit133 : k < 133
              · have hq : k = 132 := by omega
                subst k
                exact prefix12_133Ok.down
              · by_cases hsplit134 : k < 134
                · have hq : k = 133 := by omega
                  subst k
                  exact prefix12_134Ok.down
                · have hq : k = 134 := by omega
                  subst k
                  exact prefix12_135Ok.down
        · by_cases hsplit139 : k < 139
          · by_cases hsplit137 : k < 137
            · by_cases hsplit136 : k < 136
              · have hq : k = 135 := by omega
                subst k
                exact prefix12_136Ok.down
              · have hq : k = 136 := by omega
                subst k
                exact prefix12_137Ok.down
            · by_cases hsplit138 : k < 138
              · have hq : k = 137 := by omega
                subst k
                exact prefix12_138Ok.down
              · have hq : k = 138 := by omega
                subst k
                exact prefix12_139Ok.down
          · by_cases hsplit141 : k < 141
            · by_cases hsplit140 : k < 140
              · have hq : k = 139 := by omega
                subst k
                exact prefix12_140Ok.down
              · have hq : k = 140 := by omega
                subst k
                exact prefix12_141Ok.down
            · by_cases hsplit142 : k < 142
              · have hq : k = 141 := by omega
                subst k
                exact prefix12_142Ok.down
              · by_cases hsplit143 : k < 143
                · have hq : k = 142 := by omega
                  subst k
                  exact prefix12_143Ok.down
                · have hq : k = 143 := by omega
                  subst k
                  exact prefix12_144Ok.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_length : PLift (prefix12_144.length = 64) := ⟨by decide +kernel⟩

def shortCycle0 : List (ForbiddenCell × ForbiddenCell × ForbiddenCell) :=
  [((0,9),(1,9),(0,10)),
  ((0,10),(0,9),(0,11)),
  ((0,11),(1,11),(0,10)),
  ((1,9),(0,9),(2,9)),
  ((1,11),(0,11),(2,11)),
  ((2,9),(1,9),(3,9)),
  ((2,11),(1,11),(3,11)),
  ((3,8),(4,8),(3,9)),
  ((3,9),(2,9),(3,8)),
  ((3,11),(2,11),(4,11)),
  ((4,7),(5,7),(4,8)),
  ((4,8),(3,8),(4,7)),
  ((4,10),(5,10),(4,11)),
  ((4,11),(3,11),(4,10)),
  ((5,6),(6,6),(5,7)),
  ((5,7),(4,7),(5,6)),
  ((5,9),(6,9),(5,10)),
  ((5,10),(4,10),(5,9)),
  ((6,5),(7,5),(6,6)),
  ((6,6),(5,6),(6,5)),
  ((6,8),(7,8),(6,9)),
  ((6,9),(5,9),(6,8)),
  ((7,4),(8,4),(7,5)),
  ((7,5),(6,5),(7,4)),
  ((7,8),(6,8),(8,8)),
  ((8,3),(9,3),(8,4)),
  ((8,4),(7,4),(8,3)),
  ((8,6),(9,6),(8,7)),
  ((8,7),(8,6),(8,8)),
  ((8,8),(7,8),(8,7)),
  ((9,0),(10,0),(9,1)),
  ((9,1),(9,0),(9,2)),
  ((9,2),(9,1),(9,3)),
  ((9,3),(8,3),(9,2)),
  ((9,5),(10,5),(9,6)),
  ((9,6),(8,6),(9,5)),
  ((10,0),(9,0),(11,0)),
  ((10,4),(11,4),(10,5)),
  ((10,5),(9,5),(10,4)),
  ((11,0),(10,0),(11,1)),
  ((11,1),(11,0),(11,2)),
  ((11,2),(11,1),(11,3)),
  ((11,3),(11,2),(11,4)),
  ((11,4),(10,4),(11,3))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def shortCycle0Nonempty : PLift (shortCycle0 ≠ []) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def shortCycle0Ok : PLift (cycleEntriesValid 168845222223539971845010000193298184015360 shortCycle0 = true) := ⟨by decide +kernel⟩

def shortCycle1 : List (ForbiddenCell × ForbiddenCell × ForbiddenCell) :=
  [((0,9),(1,9),(0,10)),
  ((0,10),(0,9),(0,11)),
  ((0,11),(1,11),(0,10)),
  ((1,9),(0,9),(2,9)),
  ((1,11),(0,11),(2,11)),
  ((2,9),(1,9),(3,9)),
  ((2,11),(1,11),(3,11)),
  ((3,8),(4,8),(3,9)),
  ((3,9),(2,9),(3,8)),
  ((3,11),(2,11),(4,11)),
  ((4,7),(5,7),(4,8)),
  ((4,8),(3,8),(4,7)),
  ((4,10),(5,10),(4,11)),
  ((4,11),(3,11),(4,10)),
  ((5,6),(6,6),(5,7)),
  ((5,7),(4,7),(5,6)),
  ((5,9),(6,9),(5,10)),
  ((5,10),(4,10),(5,9)),
  ((6,5),(7,5),(6,6)),
  ((6,6),(5,6),(6,5)),
  ((6,8),(7,8),(6,9)),
  ((6,9),(5,9),(6,8)),
  ((7,4),(8,4),(7,5)),
  ((7,5),(6,5),(7,4)),
  ((7,7),(8,7),(7,8)),
  ((7,8),(6,8),(7,7)),
  ((8,3),(9,3),(8,4)),
  ((8,4),(7,4),(8,3)),
  ((8,6),(9,6),(8,7)),
  ((8,7),(7,7),(8,6)),
  ((9,0),(10,0),(9,1)),
  ((9,1),(9,0),(9,2)),
  ((9,2),(9,1),(9,3)),
  ((9,3),(8,3),(9,2)),
  ((9,5),(10,5),(9,6)),
  ((9,6),(8,6),(9,5)),
  ((10,0),(9,0),(11,0)),
  ((10,4),(11,4),(10,5)),
  ((10,5),(9,5),(10,4)),
  ((11,0),(10,0),(11,1)),
  ((11,1),(11,0),(11,2)),
  ((11,2),(11,1),(11,3)),
  ((11,3),(11,2),(11,4)),
  ((11,4),(10,4),(11,3))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def shortCycle1Nonempty : PLift (shortCycle1 ≠ []) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def shortCycle1Ok : PLift (cycleEntriesValid 168845222203260038121436900529900730977792 shortCycle1 = true) := ⟨by decide +kernel⟩

def shortCycle2 : List (ForbiddenCell × ForbiddenCell × ForbiddenCell) :=
  [((0,7),(1,7),(0,8)),
  ((0,8),(0,7),(0,9)),
  ((0,9),(0,8),(0,10)),
  ((0,10),(0,9),(0,11)),
  ((0,11),(1,11),(0,10)),
  ((1,6),(2,6),(1,7)),
  ((1,7),(0,7),(1,6)),
  ((1,11),(0,11),(2,11)),
  ((2,5),(3,5),(2,6)),
  ((2,6),(1,6),(2,5)),
  ((2,8),(3,8),(2,9)),
  ((2,9),(2,8),(2,10)),
  ((2,10),(2,9),(2,11)),
  ((2,11),(1,11),(2,10)),
  ((3,4),(4,4),(3,5)),
  ((3,5),(2,5),(3,4)),
  ((3,7),(4,7),(3,8)),
  ((3,8),(2,8),(3,7)),
  ((4,3),(5,3),(4,4)),
  ((4,4),(3,4),(4,3)),
  ((4,6),(5,6),(4,7)),
  ((4,7),(3,7),(4,6)),
  ((5,2),(6,2),(5,3)),
  ((5,3),(4,3),(5,2)),
  ((5,5),(6,5),(5,6)),
  ((5,6),(4,6),(5,5)),
  ((6,1),(7,1),(6,2)),
  ((6,2),(5,2),(6,1)),
  ((6,4),(7,4),(6,5)),
  ((6,5),(5,5),(6,4)),
  ((7,0),(8,0),(7,1)),
  ((7,1),(6,1),(7,0)),
  ((7,3),(8,3),(7,4)),
  ((7,4),(6,4),(7,3)),
  ((8,0),(7,0),(9,0)),
  ((8,2),(9,2),(8,3)),
  ((8,3),(7,3),(8,2)),
  ((9,0),(8,0),(10,0)),
  ((9,2),(8,2),(10,2)),
  ((10,0),(9,0),(11,0)),
  ((10,2),(9,2),(11,2)),
  ((11,0),(10,0),(11,1)),
  ((11,1),(11,0),(11,2)),
  ((11,2),(10,2),(11,1))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def shortCycle2Nonempty : PLift (shortCycle2 ≠ []) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def shortCycle2Ok : PLift (cycleEntriesValid 38118272858747289403167985317765297475456 shortCycle2 = true) := ⟨by decide +kernel⟩

def shortCycle3 : List (ForbiddenCell × ForbiddenCell × ForbiddenCell) :=
  [((0,7),(1,7),(0,8)),
  ((0,8),(0,7),(0,9)),
  ((0,9),(0,8),(0,10)),
  ((0,10),(0,9),(0,11)),
  ((0,11),(1,11),(0,10)),
  ((1,6),(2,6),(1,7)),
  ((1,7),(0,7),(1,6)),
  ((1,11),(0,11),(2,11)),
  ((2,5),(3,5),(2,6)),
  ((2,6),(1,6),(2,5)),
  ((2,8),(3,8),(2,9)),
  ((2,9),(2,8),(2,10)),
  ((2,10),(2,9),(2,11)),
  ((2,11),(1,11),(2,10)),
  ((3,3),(4,3),(3,4)),
  ((3,4),(3,3),(3,5)),
  ((3,5),(2,5),(3,4)),
  ((3,7),(4,7),(3,8)),
  ((3,8),(2,8),(3,7)),
  ((4,3),(3,3),(5,3)),
  ((4,6),(5,6),(4,7)),
  ((4,7),(3,7),(4,6)),
  ((5,2),(6,2),(5,3)),
  ((5,3),(4,3),(5,2)),
  ((5,5),(6,5),(5,6)),
  ((5,6),(4,6),(5,5)),
  ((6,1),(7,1),(6,2)),
  ((6,2),(5,2),(6,1)),
  ((6,4),(7,4),(6,5)),
  ((6,5),(5,5),(6,4)),
  ((7,0),(8,0),(7,1)),
  ((7,1),(6,1),(7,0)),
  ((7,3),(8,3),(7,4)),
  ((7,4),(6,4),(7,3)),
  ((8,0),(7,0),(9,0)),
  ((8,2),(9,2),(8,3)),
  ((8,3),(7,3),(8,2)),
  ((9,0),(8,0),(10,0)),
  ((9,2),(8,2),(10,2)),
  ((10,0),(9,0),(11,0)),
  ((10,2),(9,2),(11,2)),
  ((11,0),(10,0),(11,1)),
  ((11,1),(11,0),(11,2)),
  ((11,2),(10,2),(11,1))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def shortCycle3Nonempty : PLift (shortCycle3 ≠ []) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def shortCycle3Ok : PLift (cycleEntriesValid 38118272858747289403167980814715425918848 shortCycle3 = true) := ⟨by decide +kernel⟩

def shortCycle4 : List (ForbiddenCell × ForbiddenCell × ForbiddenCell) :=
  [((0,0),(1,0),(0,1)),
  ((0,1),(0,0),(0,2)),
  ((0,2),(1,2),(0,1)),
  ((1,0),(0,0),(2,0)),
  ((1,2),(0,2),(2,2)),
  ((2,0),(1,0),(3,0)),
  ((2,2),(1,2),(3,2)),
  ((3,0),(2,0),(4,0)),
  ((3,2),(2,2),(3,3)),
  ((3,3),(4,3),(3,2)),
  ((4,0),(3,0),(4,1)),
  ((4,1),(5,1),(4,0)),
  ((4,3),(3,3),(4,4)),
  ((4,4),(5,4),(4,3)),
  ((5,1),(4,1),(5,2)),
  ((5,2),(6,2),(5,1)),
  ((5,4),(4,4),(5,5)),
  ((5,5),(6,5),(5,4)),
  ((6,2),(5,2),(6,3)),
  ((6,3),(7,3),(6,2)),
  ((6,5),(5,5),(6,6)),
  ((6,6),(7,6),(6,5)),
  ((7,3),(6,3),(7,4)),
  ((7,4),(8,4),(7,3)),
  ((7,6),(6,6),(7,7)),
  ((7,7),(8,7),(7,6)),
  ((8,4),(7,4),(8,5)),
  ((8,5),(9,5),(8,4)),
  ((8,7),(7,7),(8,8)),
  ((8,8),(9,8),(8,7)),
  ((9,5),(8,5),(9,6)),
  ((9,6),(10,6),(9,5)),
  ((9,8),(8,8),(9,9)),
  ((9,9),(9,8),(9,10)),
  ((9,10),(9,9),(9,11)),
  ((9,11),(10,11),(9,10)),
  ((10,6),(9,6),(10,7)),
  ((10,7),(11,7),(10,6)),
  ((10,11),(9,11),(11,11)),
  ((11,7),(10,7),(11,8)),
  ((11,8),(11,7),(11,9)),
  ((11,9),(11,8),(11,10)),
  ((11,10),(11,9),(11,11)),
  ((11,11),(10,11),(11,10))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def shortCycle4Nonempty : PLift (shortCycle4 ≠ []) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def shortCycle4Ok : PLift (cycleEntriesValid 19516555703374175361614343112910073445421087 shortCycle4 = true) := ⟨by decide +kernel⟩

def shortCycle5 : List (ForbiddenCell × ForbiddenCell × ForbiddenCell) :=
  [((0,0),(1,0),(0,1)),
  ((0,1),(0,0),(0,2)),
  ((0,2),(1,2),(0,1)),
  ((1,0),(0,0),(2,0)),
  ((1,2),(0,2),(2,2)),
  ((2,0),(1,0),(3,0)),
  ((2,2),(1,2),(3,2)),
  ((3,0),(2,0),(4,0)),
  ((3,2),(2,2),(3,3)),
  ((3,3),(4,3),(3,2)),
  ((4,0),(3,0),(4,1)),
  ((4,1),(5,1),(4,0)),
  ((4,3),(3,3),(4,4)),
  ((4,4),(5,4),(4,3)),
  ((5,1),(4,1),(5,2)),
  ((5,2),(6,2),(5,1)),
  ((5,4),(4,4),(5,5)),
  ((5,5),(6,5),(5,4)),
  ((6,2),(5,2),(6,3)),
  ((6,3),(7,3),(6,2)),
  ((6,5),(5,5),(6,6)),
  ((6,6),(7,6),(6,5)),
  ((7,3),(6,3),(8,3)),
  ((7,6),(6,6),(7,7)),
  ((7,7),(8,7),(7,6)),
  ((8,3),(7,3),(8,4)),
  ((8,4),(8,3),(8,5)),
  ((8,5),(9,5),(8,4)),
  ((8,7),(7,7),(8,8)),
  ((8,8),(9,8),(8,7)),
  ((9,5),(8,5),(9,6)),
  ((9,6),(10,6),(9,5)),
  ((9,8),(8,8),(9,9)),
  ((9,9),(9,8),(9,10)),
  ((9,10),(9,9),(9,11)),
  ((9,11),(10,11),(9,10)),
  ((10,6),(9,6),(10,7)),
  ((10,7),(11,7),(10,6)),
  ((10,11),(9,11),(11,11)),
  ((11,7),(10,7),(11,8)),
  ((11,8),(11,7),(11,9)),
  ((11,9),(11,8),(11,10)),
  ((11,10),(11,9),(11,11)),
  ((11,11),(10,11),(11,10))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def shortCycle5Nonempty : PLift (shortCycle5 ≠ []) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def shortCycle5Ok : PLift (cycleEntriesValid 19516555703374175361614343076898868612501535 shortCycle5 = true) := ⟨by decide +kernel⟩

def shortCycle6 : List (ForbiddenCell × ForbiddenCell × ForbiddenCell) :=
  [((0,0),(1,0),(0,1)),
  ((0,1),(0,0),(0,2)),
  ((0,2),(0,1),(0,3)),
  ((0,3),(0,2),(0,4)),
  ((0,4),(1,4),(0,3)),
  ((1,0),(0,0),(2,0)),
  ((1,4),(0,4),(1,5)),
  ((1,5),(2,5),(1,4)),
  ((2,0),(1,0),(2,1)),
  ((2,1),(2,0),(2,2)),
  ((2,2),(2,1),(2,3)),
  ((2,3),(3,3),(2,2)),
  ((2,5),(1,5),(2,6)),
  ((2,6),(3,6),(2,5)),
  ((3,3),(2,3),(3,4)),
  ((3,4),(4,4),(3,3)),
  ((3,6),(2,6),(3,7)),
  ((3,7),(3,6),(3,8)),
  ((3,8),(4,8),(3,7)),
  ((4,4),(3,4),(4,5)),
  ((4,5),(5,5),(4,4)),
  ((4,8),(3,8),(5,8)),
  ((5,5),(4,5),(5,6)),
  ((5,6),(6,6),(5,5)),
  ((5,8),(4,8),(5,9)),
  ((5,9),(6,9),(5,8)),
  ((6,6),(5,6),(6,7)),
  ((6,7),(7,7),(6,6)),
  ((6,9),(5,9),(6,10)),
  ((6,10),(7,10),(6,9)),
  ((7,7),(6,7),(7,8)),
  ((7,8),(8,8),(7,7)),
  ((7,10),(6,10),(7,11)),
  ((7,11),(8,11),(7,10)),
  ((8,8),(7,8),(8,9)),
  ((8,9),(9,9),(8,8)),
  ((8,11),(7,11),(9,11)),
  ((9,9),(8,9),(10,9)),
  ((9,11),(8,11),(10,11)),
  ((10,9),(9,9),(11,9)),
  ((10,11),(9,11),(11,11)),
  ((11,9),(10,9),(11,10)),
  ((11,10),(11,9),(11,11)),
  ((11,11),(10,11),(11,10))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def shortCycle6Nonempty : PLift (shortCycle6 ≠ []) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def shortCycle6Ok : PLift (cycleEntriesValid 21606825659126990840064605143811631827931143 shortCycle6 = true) := ⟨by decide +kernel⟩

def shortCycle7 : List (ForbiddenCell × ForbiddenCell × ForbiddenCell) :=
  [((0,0),(1,0),(0,1)),
  ((0,1),(0,0),(0,2)),
  ((0,2),(0,1),(0,3)),
  ((0,3),(0,2),(0,4)),
  ((0,4),(1,4),(0,3)),
  ((1,0),(0,0),(2,0)),
  ((1,4),(0,4),(1,5)),
  ((1,5),(2,5),(1,4)),
  ((2,0),(1,0),(2,1)),
  ((2,1),(2,0),(2,2)),
  ((2,2),(2,1),(2,3)),
  ((2,3),(3,3),(2,2)),
  ((2,5),(1,5),(2,6)),
  ((2,6),(3,6),(2,5)),
  ((3,3),(2,3),(3,4)),
  ((3,4),(4,4),(3,3)),
  ((3,6),(2,6),(3,7)),
  ((3,7),(4,7),(3,6)),
  ((4,4),(3,4),(4,5)),
  ((4,5),(5,5),(4,4)),
  ((4,7),(3,7),(4,8)),
  ((4,8),(5,8),(4,7)),
  ((5,5),(4,5),(5,6)),
  ((5,6),(6,6),(5,5)),
  ((5,8),(4,8),(5,9)),
  ((5,9),(6,9),(5,8)),
  ((6,6),(5,6),(6,7)),
  ((6,7),(7,7),(6,6)),
  ((6,9),(5,9),(6,10)),
  ((6,10),(7,10),(6,9)),
  ((7,7),(6,7),(7,8)),
  ((7,8),(8,8),(7,7)),
  ((7,10),(6,10),(7,11)),
  ((7,11),(8,11),(7,10)),
  ((8,8),(7,8),(8,9)),
  ((8,9),(9,9),(8,8)),
  ((8,11),(7,11),(9,11)),
  ((9,9),(8,9),(10,9)),
  ((9,11),(8,11),(10,11)),
  ((10,9),(9,9),(11,9)),
  ((10,11),(9,11),(11,11)),
  ((11,9),(10,9),(11,10)),
  ((11,10),(11,9),(11,11)),
  ((11,11),(10,11),(11,10))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def shortCycle7Nonempty : PLift (shortCycle7 ≠ []) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def shortCycle7Ok : PLift (cycleEntriesValid 21606825659126357324249500850455952201109511 shortCycle7 = true) := ⟨by decide +kernel⟩

def cycleMasks : List ℕ := [168845222223539971845010000193298184015360, 168845222203260038121436900529900730977792, 38118272858747289403167985317765297475456, 38118272858747289403167980814715425918848, 19516555703374175361614343112910073445421087, 19516555703374175361614343076898868612501535, 21606825659126990840064605143811631827931143, 21606825659126357324249500850455952201109511]

def containsCycle (word : ℕ) : Bool := cycleMasks.any fun m => (word &&& m)==m

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def prefix12_cycles : PLift ((prefix12_144.all fun s => containsCycle (pBoard s)) = true) := ⟨by decide +kernel⟩


theorem forbidsCycleMask {l : List ForbiddenCell} (hl : IsSnake l) {mask : ℕ}
    (hm : mask ∈ cycleMasks) (h : ∀ p, maskHasCell mask p = true → p ∈ l) : False := by
  simp [cycleMasks] at hm
  rcases hm with
    he | he | he | he | he | he | he | he

  · subst mask
    exact cycleEntries_obstruction _ _ shortCycle0Nonempty.down shortCycle0Ok.down hl h

  · subst mask
    exact cycleEntries_obstruction _ _ shortCycle1Nonempty.down shortCycle1Ok.down hl h

  · subst mask
    exact cycleEntries_obstruction _ _ shortCycle2Nonempty.down shortCycle2Ok.down hl h

  · subst mask
    exact cycleEntries_obstruction _ _ shortCycle3Nonempty.down shortCycle3Ok.down hl h

  · subst mask
    exact cycleEntries_obstruction _ _ shortCycle4Nonempty.down shortCycle4Ok.down hl h

  · subst mask
    exact cycleEntries_obstruction _ _ shortCycle5Nonempty.down shortCycle5Ok.down hl h

  · subst mask
    exact cycleEntries_obstruction _ _ shortCycle6Nonempty.down shortCycle6Ok.down hl h

  · subst mask
    exact cycleEntries_obstruction _ _ shortCycle7Nonempty.down shortCycle7Ok.down hl h

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem widthThree_cap {l : List (Fin 12 × Fin 3)} (hl : IsSnake l) : l.length ≤ 26 := by
  by_contra h
  have hp : 0 < l.length := by omega
  let board := snakeBoard l
  have hd := snakeBoard_degreeBound hl
  have hrs := snakeBoard_rowSupport l
  have hsq := snakeBoard_noSquares hl
  have hcs := snakeBoard_columnSupport l
  have hw : 10 ≤ capScanWeight 5 board 36 := by
    have hw := (snake_capScan hl hp 5).1
    change capScanWeight 5 board 36 = _ at hw
    omega
  have hm := gridPrefix_mem (finiteGridFrames 3) 10 board hd hrs hsq 3 hcs prefix3_table
    rfl prefix3_step (fun i hi => hw.trans (finiteGrid_segment (by decide) board hd hrs hsq hi))
    36 (by decide)
  change gridPrefix board 36 ∈ prefix3_36 at hm
  have hz := List.all_eq_true.mp prefix3_cycle.down _ hm
  have he := beq_iff_eq.mp hz
  change capScanDeficit board (3*12) = 0 at he
  have hh := (snake_capScan hl hp 5).2
  change capScanDeficit board (3*12) = -1 at hh
  exact (by decide : (-1:ℤ) ≠ 0) (hh.symm.trans he)

theorem maskHasCell_testBit (mask : ℕ) (p : ForbiddenCell) :
    maskHasCell mask p = mask.testBit (12*p.2.val+p.1.val) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  unfold maskHasCell
  by_cases h : mask / 2^(12*p.2.val+p.1.val) % 2 = 1 <;> simp [h]

theorem prefixWord_mem {l : List ForbiddenCell} (p : ForbiddenCell)
    (h : (prefixWord (snakeBoard l) 144).testBit (12*p.2.val+p.1.val) = true) :
    p ∈ l := by
  have hi : 12*p.2.val+p.1.val < 144 := by
    have := p.1.isLt
    have := p.2.isLt
    omega
  rw [prefixWord_spec, if_pos hi] at h
  have hr : scanRow (12*p.2.val+p.1.val) = p.1 := by
    apply Fin.ext
    simp [scanRow, Nat.mul_add_mod, Nat.mod_eq_of_lt p.1.isLt]
  have hc : scanColumn (12*p.2.val+p.1.val) = (p.2.val : ℤ) := by
    simp [scanColumn, Nat.mul_add_div (by decide : 0 < 12), Nat.div_eq_of_lt p.1.isLt]
  rw [scanBit, hr, hc, snakeBoard_at_fin] at h
  exact h

theorem widthTwelve_cap {l : List ForbiddenCell} (hl : IsSnake l) : l.length ≤ 92 := by
  by_contra h
  have hp : 0 < l.length := by omega
  let board := snakeBoard l
  have hd := snakeBoard_degreeBound hl
  have hrs := snakeBoard_rowSupport l
  have hsq := snakeBoard_noSquares hl
  have hcs := snakeBoard_columnSupport l
  have hw : 10 ≤ capScanWeight 5 board 144 := by
    have hw := (snake_capScan hl hp 5).1
    change capScanWeight 5 board 144 = _ at hw
    omega
  have hm := gridPrefix_mem (finiteGridFrames 12) 10 board hd hrs hsq 12 hcs prefix12_table
    rfl prefix12_step (fun i hi => hw.trans (finiteGrid_segment (by decide) board hd hrs hsq hi))
    144 (by decide)
  have hz := List.all_eq_true.mp prefix12_cycles.down _ hm
  change containsCycle (prefixWord board 144) = true at hz
  unfold containsCycle at hz
  obtain ⟨mask,hm,hc⟩ := List.any_eq_true.mp hz
  apply forbidsCycleMask hl hm
  intro p hp
  apply prefixWord_mem
  have hmask := congrArg (fun w : ℕ => w.testBit (12*p.2.val+p.1.val)) (beq_iff_eq.mp hc)
  rw [maskHasCell_testBit] at hp
  rw [Nat.testBit_land, hp, Bool.and_true] at hmask
  exact hmask

def finiteValues : List ℤ := [0,9,5,12,8,5,6,8,6,7,8,11,10]

theorem finiteCapAt_start (n : ℕ) (hn : n<13) (h0 : n≠0) :
    packedScore (finiteCapAt (n*12)).1 0 = finiteValues[n]! := by
  have he : n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact finiteStart1.down
  · exact finiteStart2.down
  · exact finiteStart3.down
  · exact finiteStart4.down
  · exact finiteStart5.down
  · exact finiteStart6.down
  · exact finiteStart7.down
  · exact finiteStart8.down
  · exact finiteStart9.down
  · exact finiteStart10.down
  · exact finiteStart11.down
  · exact finiteStart12.down

theorem finiteValues_bound (n k : ℕ) (hn : n<13) (h0 : n≠0) (h3 : n≠3) (h12 : n≠12)
    (hw : (3:ℤ)*k-22*n-5 ≤ finiteValues[n]!) : k ≤ prediction n := by
  interval_cases n <;> norm_num [finiteValues,prediction,exceptionalValues] at * <;> omega

theorem finiteCap_bound {n : ℕ} {l : List (Fin 12 × Fin n)} (hn : n < 13)
    (hl : IsSnake l) : l.length ≤ prediction n := by
  by_cases he : 0 < l.length
  · by_cases h0 : n=0
    · subst n
      exact (snakeList_length_le hl).trans (by decide)
    by_cases h3 : n=3
    · subst n
      exact widthThree_cap hl
    by_cases h12 : n=12
    · subst n
      exact widthTwelve_cap hl
    have hweight := (snake_capScan hl he 5).1
    have hw := finiteGrid_segment (by omega : n≤12) (snakeBoard l)
      (snakeBoard_degreeBound hl) (snakeBoard_rowSupport l) (snakeBoard_noSquares hl)
      (by omega : 0≤n*12)
    rw [prefixRoom_grid] at hw
    change capScanWeight 5 (snakeBoard l) (n*12) ≤
      capScanWeight 5 (snakeBoard l) 0 + scanFrameScore (finiteCapAt (n*12)) (snakeBoard l) 0 0 at hw
    rw [capScanStart_eq _ _ n (snakeBoard_columnSupport l), hweight] at hw
    simp only [capScanWeight, Finset.range_zero, Finset.sum_empty, zero_add] at hw
    rw [finiteCapAt_start n hn h0] at hw
    exact finiteValues_bound n l.length hn h0 h3 h12 hw
  · omega

theorem maximum_eq_prediction (n : ℕ) : a n = prediction n := by
  apply le_antisymm _ (prediction_le_a n)
  apply a_le_of_snakeLengths
  intro l hl
  by_cases hn : n < 13
  · exact finiteCap_bound hn hl
  · exact tailCap_bound (by omega) hl

end OMA.S_oeis_a397153

theorem OMA.solution : type_of% @OMA.S_oeis_a397153.main :=
  OMA.S_oeis_a397153.generating_function_of_prediction OMA.S_oeis_a397153.maximum_eq_prediction
