import OMAReductions.R_oeis_a196778_R1
import Mathlib

namespace OMA.Aux_pratt

def pm' : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | f+1, b, e, m => if e = 0 then 1 % m else (if e % 2 = 1 then b * pm' f (b*b%m) (e/2) m % m else pm' f (b*b%m) (e/2) m)

theorem pm'_eq (m : ℕ) : ∀ f b e, e < 2^f → pm' f b e m = b^e % m := by
  intro f; induction f with
  | zero =>
    intro b e he
    have : e = 0 := by simpa using he
    subst this; simp [pm']
  | succ f ih =>
    intro b e he
    by_cases h0 : e = 0
    · subst h0; simp [pm']
    · have hlt : e/2 < 2^f := by rw [pow_succ] at he; omega
      have key : b^e = (if e % 2 = 1 then b else 1) * (b*b)^(e/2) := by
        rw [← pow_two, ← pow_mul]
        rcases Nat.mod_two_eq_zero_or_one e with h | h
        · rw [if_neg (by omega), one_mul]; congr 1; omega
        · rw [if_pos h, ← pow_succ']; congr 1; omega
      simp only [pm', h0, if_false]
      rw [ih _ _ hlt]
      rcases Nat.mod_two_eq_zero_or_one e with h | h
      · rw [if_neg (by omega), key, if_neg (by omega), one_mul, Nat.pow_mod (b*b)]
      · rw [if_pos h, key, if_pos h, Nat.mul_mod_mod]
        rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]

def pm (b e m : ℕ) : ℕ := pm' 64 b e m

theorem zm (p a e : ℕ) (hp : 1 < p) : ((a : ZMod p))^e = 1 ↔ a^e % p = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt hp]

theorem hcl_aux (qs : List (ℕ × ℕ)) (hq : ∀ x ∈ qs, x.1.Prime) :
    ∀ q, q.Prime → q ∣ (qs.map fun x => x.1^x.2).prod → ∃ x ∈ qs, x.1 = q := by
  induction qs with
  | nil => intro q hq' hd; simp at hd; exact absurd hd hq'.one_lt.ne'
  | cons x xs ih =>
    intro q hq' hd
    simp only [List.map_cons, List.prod_cons] at hd
    rcases (Nat.Prime.dvd_mul hq').1 hd with h | h
    · have h3 := hq'.dvd_of_dvd_pow h
      have h4 := (Nat.prime_dvd_prime_iff_eq hq' (hq x (List.mem_cons_self))).1 h3
      exact ⟨x, List.mem_cons_self, h4.symm⟩
    · obtain ⟨y, hy, hy2⟩ := ih (fun z hz => hq z (List.mem_cons_of_mem _ hz)) q hq' h
      exact ⟨y, List.mem_cons_of_mem _ hy, hy2⟩

theorem pratt (p a : ℕ) (qs : List (ℕ × ℕ)) (hp : 1 < p) (hlt : p < 2^64)
    (hf : (qs.map fun x => x.1^x.2).prod = p-1) (hq : ∀ x ∈ qs, x.1.Prime)
    (h1 : pm a (p-1) p = 1) (h2 : ∀ x ∈ qs, pm a ((p-1)/x.1) p ≠ 1) : p.Prime := by
  have hcl := hcl_aux qs hq
  have hb : ∀ e, e ≤ p - 1 → pm a e p = a^e % p := fun e he =>
    pm'_eq p 64 a e (lt_of_le_of_lt he (by omega))
  apply lucas_primality p (a : ZMod p)
  · rw [zm p a _ hp, ← hb _ le_rfl]; exact h1
  · intro q hqp hqd
    obtain ⟨x, hx, rfl⟩ := hcl q hqp (by rw [hf]; exact hqd)
    intro h
    apply h2 x hx
    rw [hb _ (Nat.div_le_self _ _)]
    exact (zm p a _ hp).1 h

theorem pr_2 : Nat.Prime 2 := by norm_num

theorem pr_3 : Nat.Prime 3 := by norm_num

theorem pr_5 : Nat.Prime 5 := by norm_num

theorem pr_7 : Nat.Prime 7 := by norm_num

theorem pr_11 : Nat.Prime 11 := by norm_num

theorem pr_13 : Nat.Prime 13 := by norm_num

theorem pr_17 : Nat.Prime 17 := by norm_num

theorem pr_19 : Nat.Prime 19 := by norm_num

theorem pr_23 : Nat.Prime 23 := by norm_num

theorem pr_29 : Nat.Prime 29 := by norm_num

theorem pr_31 : Nat.Prime 31 := by norm_num

theorem pr_37 : Nat.Prime 37 := by norm_num

theorem pr_41 : Nat.Prime 41 := by norm_num

theorem pr_47 : Nat.Prime 47 := by norm_num

theorem pr_53 : Nat.Prime 53 := by norm_num

theorem pr_59 : Nat.Prime 59 := by norm_num

theorem pr_61 : Nat.Prime 61 := by norm_num

theorem pr_71 : Nat.Prime 71 := by norm_num

theorem pr_73 : Nat.Prime 73 := by norm_num

theorem pr_89 : Nat.Prime 89 := by norm_num

theorem pr_103 : Nat.Prime 103 := by norm_num

theorem pr_109 : Nat.Prime 109 := by norm_num

theorem pr_137 : Nat.Prime 137 := by norm_num

theorem pr_157 : Nat.Prime 157 := by norm_num

theorem pr_163 : Nat.Prime 163 := by norm_num

theorem pr_181 : Nat.Prime 181 := by norm_num

theorem pr_227 : Nat.Prime 227 := by norm_num

theorem pr_257 : Nat.Prime 257 := by norm_num

theorem pr_349 : Nat.Prime 349 := by norm_num

theorem pr_479 : Nat.Prime 479 := by norm_num

theorem pr_683 : Nat.Prime 683 := by norm_num

theorem pr_773 : Nat.Prime 773 := by norm_num

theorem pr_1033 : Nat.Prime 1033 := by norm_num

theorem pr_1291 : Nat.Prime 1291 := by norm_num

theorem pr_1327 : Nat.Prime 1327 := by norm_num

theorem pr_1613 : Nat.Prime 1613 := by norm_num

theorem pr_1871 : Nat.Prime 1871 := by norm_num

theorem pr_2179 : Nat.Prime 2179 := by norm_num

theorem pr_2207 : Nat.Prime 2207 := by norm_num

theorem pr_2621 : Nat.Prime 2621 := by norm_num

theorem pr_2731 : Nat.Prime 2731 := by norm_num

theorem pr_4583 : Nat.Prime 4583 := by norm_num

theorem pr_6203 : Nat.Prime 6203 := by norm_num

theorem pr_7993 : Nat.Prime 7993 := by norm_num

theorem pr_8191 : Nat.Prime 8191 := by norm_num

theorem pr_12487 : Nat.Prime 12487 := by norm_num

theorem pr_16843 : Nat.Prime 16843 := by norm_num

theorem pr_34303 : Nat.Prime 34303 := by norm_num

theorem pr_61681 : Nat.Prime 61681 := by norm_num

theorem pr_65537 : Nat.Prime 65537 := by norm_num

theorem pr_70051 : Nat.Prime 70051 := by norm_num

theorem pr_87211 : Nat.Prime 87211 := by norm_num

theorem pr_150517 : Nat.Prime 150517 := by norm_num

theorem pr_178481 : Nat.Prime 178481 := by norm_num

theorem pr_555767 : Nat.Prime 555767 := by norm_num

theorem pr_665789 : Nat.Prime 665789 := by norm_num

theorem pr_4194301 : Nat.Prime 4194301 := by
  refine pratt 4194301 7 [(2, 2), (3, 1), (5, 2), (11, 1), (31, 1), (41, 1)] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_5
  · exact pr_11
  · exact pr_31
  · exact pr_41

theorem pr_16777213 : Nat.Prime 16777213 := by
  refine pratt 16777213 5 [(2, 2), (3, 1), (23, 1), (89, 1), (683, 1)] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_23
  · exact pr_89
  · exact pr_683

theorem pr_67108859 : Nat.Prime 67108859 := by
  refine pratt 67108859 2 [(2, 1), (479, 1), (70051, 1)] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact pr_2
  · exact pr_479
  · exact pr_70051

theorem pr_268435459 : Nat.Prime 268435459 := by
  refine pratt 268435459 2 [(2, 1), (3, 4), (19, 1), (87211, 1)] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_19
  · exact pr_87211

theorem pr_3033169 : Nat.Prime 3033169 := by
  refine pratt 3033169 7 [(2, 4), (3, 1), (29, 1), (2179, 1)] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_29
  · exact pr_2179

theorem pr_1073741827 : Nat.Prime 1073741827 := by
  refine pratt 1073741827 2 [(2, 1), (3, 1), (59, 1), (3033169, 1)] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_59
  · exact pr_3033169

theorem pr_22605091 : Nat.Prime 22605091 := by
  refine pratt 22605091 11 [(2, 1), (3, 1), (5, 1), (23, 1), (181, 2)] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_5
  · exact pr_23
  · exact pr_181

theorem pr_4294967291 : Nat.Prime 4294967291 := by
  refine pratt 4294967291 2 [(2, 1), (5, 1), (19, 1), (22605091, 1)] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_5
  · exact pr_19
  · exact pr_22605091

theorem pr_1684301 : Nat.Prime 1684301 := by
  refine pratt 1684301 2 [(2, 2), (5, 2), (16843, 1)] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact pr_2
  · exact pr_5
  · exact pr_16843

theorem pr_2863311701 : Nat.Prime 2863311701 := by
  refine pratt 2863311701 2 [(2, 2), (5, 2), (17, 1), (1684301, 1)] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_5
  · exact pr_17
  · exact pr_1684301

theorem pr_17179870207 : Nat.Prime 17179870207 := by
  refine pratt 17179870207 5 [(2, 1), (3, 1), (2863311701, 1)] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_2863311701

theorem pr_6871947673 : Nat.Prime 6871947673 := by
  refine pratt 6871947673 5 [(2, 3), (3, 1), (17, 1), (257, 1), (65537, 1)] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_17
  · exact pr_257
  · exact pr_65537

theorem pr_68719476731 : Nat.Prime 68719476731 := by
  refine pratt 68719476731 2 [(2, 1), (5, 1), (6871947673, 1)] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact pr_2
  · exact pr_5
  · exact pr_6871947673

theorem pr_1003204039 : Nat.Prime 1003204039 := by
  refine pratt 1003204039 3 [(2, 1), (3, 1), (163, 1), (773, 1), (1327, 1)] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_163
  · exact pr_773
  · exact pr_1327

theorem pr_274877906687 : Nat.Prime 274877906687 := by
  refine pratt 274877906687 5 [(2, 1), (137, 1), (1003204039, 1)] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact pr_2
  · exact pr_137
  · exact pr_1003204039

theorem pr_36650387593 : Nat.Prime 36650387593 := by
  refine pratt 36650387593 5 [(2, 3), (3, 2), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_7
  · exact pr_13
  · exact pr_19
  · exact pr_37
  · exact pr_73
  · exact pr_109

theorem pr_1099511627791 : Nat.Prime 1099511627791 := by
  refine pratt 1099511627791 3 [(2, 1), (3, 1), (5, 1), (36650387593, 1)] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_5
  · exact pr_36650387593

theorem pr_3498493 : Nat.Prime 3498493 := by
  refine pratt 3498493 2 [(2, 2), (3, 1), (47, 1), (6203, 1)] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_47
  · exact pr_6203

theorem pr_4398046511119 : Nat.Prime 4398046511119 := by
  refine pratt 4398046511119 7 [(2, 1), (3, 1), (13, 1), (71, 1), (227, 1), (3498493, 1)] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_13
  · exact pr_71
  · exact pr_227
  · exact pr_3498493

theorem pr_17592186044399 : Nat.Prime 17592186044399 := by
  refine pratt 17592186044399 7 [(2, 1), (7, 1), (4583, 1), (7993, 1), (34303, 1)] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_7
  · exact pr_4583
  · exact pr_7993
  · exact pr_34303

theorem pr_6020681 : Nat.Prime 6020681 := by
  refine pratt 6020681 3 [(2, 3), (5, 1), (150517, 1)] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact pr_2
  · exact pr_5
  · exact pr_150517

theorem pr_1947973 : Nat.Prime 1947973 := by
  refine pratt 1947973 2 [(2, 2), (3, 1), (13, 1), (12487, 1)] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_13
  · exact pr_12487

theorem pr_70368744177679 : Nat.Prime 70368744177679 := by
  refine pratt 70368744177679 3 [(2, 1), (3, 1), (1947973, 1), (6020681, 1)] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_1947973
  · exact pr_6020681

theorem pr_10038817 : Nat.Prime 10038817 := by
  refine pratt 10038817 7 [(2, 5), (3, 5), (1291, 1)] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_1291

theorem pr_6203988907 : Nat.Prime 6203988907 := by
  refine pratt 6203988907 2 [(2, 1), (3, 1), (103, 1), (10038817, 1)] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_103
  · exact pr_10038817

theorem pr_281474976710591 : Nat.Prime 281474976710591 := by
  refine pratt 281474976710591 31 [(2, 1), (5, 1), (13, 1), (349, 1), (6203988907, 1)] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_5
  · exact pr_13
  · exact pr_349
  · exact pr_6203988907

theorem pr_1125899906826241 : Nat.Prime 1125899906826241 := by
  refine pratt 1125899906826241 22 [(2, 14), (3, 3), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_5
  · exact pr_7
  · exact pr_13
  · exact pr_19
  · exact pr_37
  · exact pr_73
  · exact pr_109

theorem pr_4503599627366401 : Nat.Prime 4503599627366401 := by
  refine pratt 4503599627366401 19 [(2, 12), (3, 1), (5, 2), (11, 1), (17, 1), (31, 1), (41, 1), (61681, 1)] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_5
  · exact pr_11
  · exact pr_17
  · exact pr_31
  · exact pr_41
  · exact pr_61681

theorem pr_2796203 : Nat.Prime 2796203 := by
  refine pratt 2796203 5 [(2, 1), (23, 1), (89, 1), (683, 1)] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_23
  · exact pr_89
  · exact pr_683

theorem pr_18014398509481729 : Nat.Prime 18014398509481729 := by
  refine pratt 18014398509481729 21 [(2, 8), (3, 1), (47, 1), (178481, 1), (2796203, 1)] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_47
  · exact pr_178481
  · exact pr_2796203

theorem pr_72057594037927931 : Nat.Prime 72057594037927931 := by
  refine pratt 72057594037927931 6 [(2, 1), (5, 1), (1871, 1), (2207, 1), (2621, 1), (665789, 1)] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_5
  · exact pr_1871
  · exact pr_2207
  · exact pr_2621
  · exact pr_665789

theorem pr_288230376151711681 : Nat.Prime 288230376151711681 := by
  refine pratt 288230376151711681 11 [(2, 6), (3, 1), (5, 1), (53, 1), (157, 1), (1613, 1), (2731, 1), (8191, 1)] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_5
  · exact pr_53
  · exact pr_157
  · exact pr_1613
  · exact pr_2731
  · exact pr_8191

theorem pr_3780781 : Nat.Prime 3780781 := by
  refine pratt 3780781 2 [(2, 2), (3, 1), (5, 1), (61, 1), (1033, 1)] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_5
  · exact pr_61
  · exact pr_1033

theorem pr_8119165525400329 : Nat.Prime 8119165525400329 := by
  refine pratt 8119165525400329 19 [(2, 3), (3, 1), (7, 1), (23, 1), (555767, 1), (3780781, 1)] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr_2
  · exact pr_3
  · exact pr_7
  · exact pr_23
  · exact pr_555767
  · exact pr_3780781

theorem pr_1152921504606846719 : Nat.Prime 1152921504606846719 := by
  refine pratt 1152921504606846719 17 [(2, 1), (71, 1), (8119165525400329, 1)] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact pr_2
  · exact pr_71
  · exact pr_8119165525400329

end OMA.Aux_pratt

open OMA.Aux_pratt in
theorem OMA.solution : OMA.R_oeis_a196778_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨0, by norm_num, -1, -1, by norm_num, by norm_num, 2, (by norm_num : Nat.Prime 2), by norm_num⟩
  · exact ⟨1, by norm_num, 1, -1, by norm_num, by norm_num, 19, (by norm_num : Nat.Prime 19), by norm_num⟩
  · exact ⟨1, by norm_num, 1, -1, by norm_num, by norm_num, 67, (by norm_num : Nat.Prime 67), by norm_num⟩
  · exact ⟨1, by norm_num, -1, -1, by norm_num, by norm_num, 251, (by norm_num : Nat.Prime 251), by norm_num⟩
  · exact ⟨1, by norm_num, -1, 1, by norm_num, by norm_num, 1021, (by norm_num : Nat.Prime 1021), by norm_num⟩
  · exact ⟨1, by norm_num, 1, -1, by norm_num, by norm_num, 4099, (by norm_num : Nat.Prime 4099), by norm_num⟩
  · exact ⟨1, by norm_num, -1, 1, by norm_num, by norm_num, 16381, (by norm_num : Nat.Prime 16381), by norm_num⟩
  · exact ⟨1, by norm_num, 1, -1, by norm_num, by norm_num, 65539, (by norm_num : Nat.Prime 65539), by norm_num⟩
  · exact ⟨1, by norm_num, 1, -1, by norm_num, by norm_num, 262147, (by norm_num : Nat.Prime 262147), by norm_num⟩
  · exact ⟨1, by norm_num, -1, 1, by norm_num, by norm_num, 1048573, (by norm_num : Nat.Prime 1048573), by norm_num⟩
  · exact ⟨1, by norm_num, -1, 1, by norm_num, by norm_num, 4194301, pr_4194301, by norm_num⟩
  · exact ⟨1, by norm_num, -1, 1, by norm_num, by norm_num, 16777213, pr_16777213, by norm_num⟩
  · exact ⟨1, by norm_num, -1, -1, by norm_num, by norm_num, 67108859, pr_67108859, by norm_num⟩
  · exact ⟨1, by norm_num, 1, -1, by norm_num, by norm_num, 268435459, pr_268435459, by norm_num⟩
  · exact ⟨1, by norm_num, 1, -1, by norm_num, by norm_num, 1073741827, pr_1073741827, by norm_num⟩
  · exact ⟨1, by norm_num, -1, -1, by norm_num, by norm_num, 4294967291, pr_4294967291, by norm_num⟩
  · exact ⟨5, by norm_num, 1, -1, by norm_num, by norm_num, 17179870207, pr_17179870207, by norm_num⟩
  · exact ⟨1, by norm_num, -1, -1, by norm_num, by norm_num, 68719476731, pr_68719476731, by norm_num⟩
  · exact ⟨4, by norm_num, -1, -1, by norm_num, by norm_num, 274877906687, pr_274877906687, by norm_num⟩
  · exact ⟨2, by norm_num, 1, -1, by norm_num, by norm_num, 1099511627791, pr_1099511627791, by norm_num⟩
  · exact ⟨2, by norm_num, 1, -1, by norm_num, by norm_num, 4398046511119, pr_4398046511119, by norm_num⟩
  · exact ⟨2, by norm_num, -1, -1, by norm_num, by norm_num, 17592186044399, pr_17592186044399, by norm_num⟩
  · exact ⟨2, by norm_num, 1, -1, by norm_num, by norm_num, 70368744177679, pr_70368744177679, by norm_num⟩
  · exact ⟨3, by norm_num, -1, -1, by norm_num, by norm_num, 281474976710591, pr_281474976710591, by norm_num⟩
  · exact ⟨7, by norm_num, -1, 1, by norm_num, by norm_num, 1125899906826241, pr_1125899906826241, by norm_num⟩
  · exact ⟨6, by norm_num, -1, 1, by norm_num, by norm_num, 4503599627366401, pr_4503599627366401, by norm_num⟩
  · exact ⟨4, by norm_num, -1, 1, by norm_num, by norm_num, 18014398509481729, pr_18014398509481729, by norm_num⟩
  · exact ⟨1, by norm_num, -1, -1, by norm_num, by norm_num, 72057594037927931, pr_72057594037927931, by norm_num⟩
  · exact ⟨3, by norm_num, -1, 1, by norm_num, by norm_num, 288230376151711681, pr_288230376151711681, by norm_num⟩
  · exact ⟨4, by norm_num, -1, -1, by norm_num, by norm_num, 1152921504606846719, pr_1152921504606846719, by norm_num⟩
