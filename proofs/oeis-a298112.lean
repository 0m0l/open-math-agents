import OMAStatements.S_oeis_a298112

namespace P

def T : ℕ → ℕ → ℕ
  | 0, _ => 3
  | n+1, i => if i ≤ n then T n i else
    T n n + 1 + if ∃ j < n+1, 2 ≤ j ∧ 2 * T n j - T n (j-1) + 3*j = T n n + 1 then 1 else 0

def B (n : ℕ) := T n n
def A (n : ℕ) := if n < 2 then n+1 else 2 * B n - B (n-1) + 3*n

theorem E (n i) (h : i ≤ n) : T n i = B i := by
  induction n with
  | zero => obtain rfl : i = 0 := by omega
            rfl
  | succ n ih =>
    rcases h.lt_or_eq with h | rfl
    · rw [T, if_pos (by omega), ih (by omega)]
    · rfl

theorem Bs (n) : B (n+1) = B n + 1 +
    if ∃ j < n+1, 2 ≤ j ∧ 2 * B j - B (j-1) + 3*j = B n + 1 then 1 else 0 := by
  show T (n+1) (n+1) = _
  rw [T, if_neg (by omega), E n n le_rfl]
  congr 2
  exact propext (exists_congr fun j => and_congr_right fun h => by rw [E n j (by omega), E n (j-1) (by omega)])

theorem Bl (n) : B n < B (n+1) ∧ B (n+1) ≤ B n + 2 := by
  rw [Bs]; split_ifs <;> omega

theorem Bg (n) : n + 3 ≤ B n := by
  induction n with
  | zero => decide
  | succ n ih => have := Bl n; omega

theorem BM : StrictMono B := strictMono_nat_of_lt_succ fun n => (Bl n).1

theorem Ab (j) : j < 2 ∧ A j = j+1 ∨ 2 ≤ j ∧ B j + 7 ≤ A j ∧ A j = 2 * B j - B (j-1) + 3*j := by
  rcases j with _|_|j <;> simp [A]
  have := Bl (j+1); omega

theorem Ag (j) : A j < A (j+1) ∧ (j = 0 ∨ A j + 3 ≤ A (j+1)) := by
  rcases j with _|_|j <;> simp [A]
  have := Bl (j+1); have := Bl (j+1+1); omega

theorem AM : StrictMono A := strictMono_nat_of_lt_succ fun j => (Ag j).1

theorem Y (n) : B (n+1) = B n + 1 ∧ B n + 1 ∉ Set.range A ∨ B (n+1) = B n + 2 ∧ B n + 1 ∈ Set.range A := by
  have : (∃ j < n+1, 2 ≤ j ∧ 2 * B j - B (j-1) + 3*j = B n + 1) ↔ B n + 1 ∈ Set.range A := by
    refine ⟨fun ⟨j, _, h, e⟩ => ⟨j, by rw [A, if_neg (by omega), e]⟩, ?_⟩
    rintro ⟨j, hj⟩
    have := Bg n
    have := Bl n
    rcases Ab j with ⟨h, e⟩ | ⟨h, k, e⟩
    · omega
    · exact ⟨j, by_contra fun c => by have := BM.monotone (show n+1 ≤ j by omega); omega, h, by omega⟩
  rw [← this, Bs]; split_ifs with h; exacts [.inr ⟨rfl, h⟩, .inl ⟨rfl, h⟩]

theorem nB (i) : B i ∉ Set.range A := by
  induction i with
  | zero => rintro ⟨j, h⟩; have := Bg j; rcases Ab j with ⟨_, e⟩ | ⟨-, k, -⟩ <;> rw [show B 0 = 3 from rfl] at h <;> omega
  | succ i ih =>
    rcases Y i with ⟨e, h⟩ | ⟨e, j', h'⟩
    · rwa [e]
    rintro ⟨j, hj⟩
    have := AM.lt_iff_lt.1 (show A j' < A j by omega)
    have := AM.monotone (show j'+1 ≤ j by omega)
    have := Ag j'
    have := Bg i
    rcases Ab j' with h | h <;> omega

theorem cv (i m) (h : m ∉ Set.range A) (l : 3 ≤ m) (u : m ≤ B i) : m ∈ Set.range B := by
  induction i with
  | zero => exact ⟨0, by change m ≤ 3 at u; change 3 = m; omega⟩
  | succ i ih =>
    by_cases c : m ≤ B i
    · exact ih c
    rcases Y i with ⟨e, -⟩ | ⟨e, k⟩
    · exact ⟨i+1, by omega⟩
    obtain rfl | rfl : m = B i + 1 ∨ m = B i + 2 := by omega
    exacts [(h k).elim, ⟨i+1, e⟩]

end P

open P in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a298112.main) := fun H => by
  have := (H A B ⟨rfl, rfl, rfl, by decide +kernel, by decide +kernel, fun n h => ?_, AM, BM,
    fun m _ => ⟨by rintro ⟨i, rfl⟩; exact nB i, fun h => cv m m h ?_ (by have := Bg m; omega)⟩⟩ 7 (by norm_num)).1
  · rw [show B 7 = 10 by decide +kernel] at this
    norm_num at this
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  · rcases Ab n with _ | ⟨-, -, e⟩
    · omega
    have := BM.monotone (n.sub_le 1)
    change (A n : ℤ) = 2 * _ - 1 * _ + _
    omega
  · rcases (show m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with rfl | rfl | l
    exacts [(h ⟨0, rfl⟩).elim, (h ⟨1, rfl⟩).elim, l]
