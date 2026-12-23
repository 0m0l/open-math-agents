import OMAStatements.S_oeis_a362743
open OMA.S_oeis_a362743 Finset

abbrev X : Finset ℕ := {1,3,4,10,12,18}

def P (B n : ℕ) := ∃ T : Finset ℕ, (∀ x ∈ T, (∃ a b, x = 4^a+5^b) ∧ x ≤ B) ∧ ∑ x ∈ T, x = n

lemma E {B U} (x) (hx : ∃ a b, x = 4^a+5^b) (hB : B < x) (ho : 19+x ≤ U+1) (h : ∀ n, 19 ≤ n → n ≤ U → P B n) (n) (h1 : 19 ≤ n) (h2 : n ≤ U+x) : P x n := by
  by_cases n ≤ U
  · obtain ⟨T, hT, s⟩ := h n h1 ‹_›
    exact ⟨T, fun y hy => ⟨(hT y hy).1, (hT y hy).2.trans hB.le⟩, s⟩
  obtain ⟨T, hT, s⟩ := h (n-x) (by omega) (by omega)
  refine ⟨insert x T, by simp only [mem_insert]; rintro y (rfl|hy); exacts [⟨hx, le_rfl⟩, ⟨(hT y hy).1, (hT y hy).2.trans hB.le⟩], ?_⟩
  rw [sum_insert fun h => by have := (hT x h).2; omega]; omega

def S0 := (range 3 ×ˢ range 3).image fun p : ℕ × ℕ => 4^p.1+5^p.2

lemma B0 (n) (h0 : 0 < n) (hn : n ∉ X) (h : n ≤ 84) : P 41 n := by
  obtain ⟨T, hT, s⟩ := (by decide +kernel : ∀ n ∈ Icc 1 84, n ∉ X → ∃ T ∈ S0.powerset, ∑ x ∈ T, x = n) n (mem_Icc.2 ⟨h0, h⟩) hn
  refine ⟨T, fun x hx => ?_, s⟩
  have := mem_powerset.1 hT hx
  obtain ⟨⟨a,b⟩, -, rfl⟩ := mem_image.1 this
  exact ⟨⟨a,b,rfl⟩, (by decide : ∀ x ∈ S0, x ≤ 41) _ this⟩

lemma L (m : ℕ) : ∀ n, 19 ≤ n → n ≤ 4^m*64+20 → P (4^m*16+25) n := by
  induction m with
  | zero => exact fun n h1 h2 => B0 n (by omega) (by simp; omega) (by omega)
  | succ m ih =>
    have := Nat.one_le_pow m 4 (by norm_num)
    rw [pow_succ]
    intro n h1 h2
    exact E _ ⟨m+3,2,by ring⟩ (by omega) (by omega) (E (4^m*64+5) ⟨m+3,1,by ring⟩ (by omega) (by omega) (E (4^m*64+1) ⟨m+3,0,by ring⟩ (by omega) (by omega) ih)) n h1 (by omega)

lemma N (n) (hn : n ∈ X) : ¬IsRepresentable n := by
  rintro ⟨S, hS, rfl⟩
  have : S ⊆ {2,5,6,9,17} := fun x hx => by
    obtain ⟨a,b,rfl⟩ := hS x hx
    have := single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hx
    have := (by decide : ∀ n ∈ X, n ≤ 18) _ hn
    have := Nat.lt_pow_self (n := a) (by decide : 1 < 4)
    have := Nat.lt_pow_self (n := b) (by decide : 1 < 5)
    exact (by decide +kernel : ∀ a < 18, ∀ b < 18, 4^a+5^b ≤ 18 → 4^a+5^b ∈ ({2,5,6,9,17} : Finset ℕ)) a (by omega) b (by omega) (by omega)
  exact (by decide : ∀ T ∈ ({2,5,6,9,17} : Finset ℕ).powerset, ∑ x ∈ T, x ∉ X) S (mem_powerset.2 this) hn

theorem OMA.solution : type_of% @OMA.S_oeis_a362743.main := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h0, h⟩
    by_contra hn
    have := Nat.lt_pow_self (n := n) (by decide : 1 < 4)
    have R : ∀ {B}, P B n → IsRepresentable n := fun ⟨T, hT, s⟩ => ⟨T, fun x hx => (hT x hx).1, s⟩
    by_cases n ≤ 84
    exacts [h (R (B0 n h0 (by simpa using hn) ‹_›)), h (R (L n n (by omega) (by omega)))]
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> exact ⟨by norm_num, N _ (by decide)⟩
