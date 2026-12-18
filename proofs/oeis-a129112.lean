/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @max-otc (upstream commit ab7d8bc562c19f2b51bfc768cfdba09ca1f8f2ba).
Proof from @bufoproover (PR #226799, commit 4c9b1b201496237c8ae07e54b1cfd899a20ffa60).
Source: https://github.com/bufoproover/open-math-agents/blob/4c9b1b201496237c8ae07e54b1cfd899a20ffa60/proofs/oeis-a129112.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_oeis_a129112
open OMA.S_oeis_a129112
open Filter Finset
namespace OMA

def nums (n : ℕ) : List ℕ := (List.range n).filter (fun a => decide (IsSemiprime a))
def decimal (n : ℕ) : List ℕ := (Nat.digits 10 n).reverse
def digitsBelow (n : ℕ) : List ℕ := (nums n).flatMap decimal

lemma semidouble {p : ℕ} (hp : Nat.Prime p) : IsSemiprime (2*p) := by
  unfold IsSemiprime
  have h := Nat.perm_primeFactorsList_mul Nat.prime_two.ne_zero hp.ne_zero
  have hp' : p.primeFactorsList.length = 1 := by
    have hq := (Nat.primeFactorsList_unique (by simp : [p].prod = p) (by simpa using hp)).length_eq
    simpa using hq.symm
  simpa [hp'] using h.length_eq

lemma primebound {m : ℕ} (hm : 0 < m) : m.centralBinom ≤ (2*m) ^ (Nat.primesLE (2*m)).card := by
  rw [← Nat.prod_pow_factorization_centralBinom]
  have h : (Nat.primesLE (2*m)) ⊆ range (2*m+1) := by
    intro p hp
    have := Nat.mem_primesLE.mp hp
    exact mem_range.mpr (by omega)
  rw [← Finset.prod_subset h]
  · simpa [Nat.centralBinom_eq_two_mul_choose] using Finset.prod_le_prod' (s := Nat.primesLE (2*m)) (fun p _ =>
        Nat.pow_factorization_choose_le (p := p) (k := m) (by omega : 0 < 2*m))
  · intro p hp hp'
    have hnp : ¬ p.Prime := by
      intro hp''
      exact hp' (Nat.mem_primesLE.mpr ⟨by have := mem_range.mp hp; omega, hp''⟩)
    simp [Nat.factorization_eq_zero_of_not_prime _ hnp]

lemma centlow (m : ℕ) : 2^m ≤ m.centralBinom := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    apply Nat.le_of_mul_le_mul_left (c := m+1) _ (by omega)
    rw [Nat.succ_mul_centralBinom_succ]
    calc
      _ = (2 * (m+1)) * 2^m := by ring
      _ ≤ (2 * (2*m+1)) * m.centralBinom := Nat.mul_le_mul (by omega) ih

lemma semilow {m d n : ℕ} (hm : 0 < m) (hp : 2*m ≤ 2^d) (hn : 4*m < n) :
    m ≤ d * ((range n).filter IsSemiprime).card := by
  have hcard : (Nat.primesLE (2*m)).card ≤ ((range n).filter IsSemiprime).card := by
    apply Finset.card_le_card_of_injOn (fun p => 2*p)
    · intro p hp
      have ⟨h₁,h₂⟩ := Nat.mem_primesLE.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega), semidouble h₂⟩
    · intro a ha b hb hab
      dsimp at hab
      omega
  apply (pow_le_pow_iff_right₀ (show (1:ℕ) < 2 by decide)).mp
  calc
    2^m ≤ m.centralBinom := centlow _
    _ ≤ (2*m) ^ (Nat.primesLE (2*m)).card := primebound hm
    _ ≤ (2^d) ^ (Nat.primesLE (2*m)).card := Nat.pow_le_pow_left hp _
    _ = 2 ^ (d * (Nat.primesLE (2*m)).card) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (d * ((range n).filter IsSemiprime).card) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hcard)

lemma decimal_len_le {n d : ℕ} (h : n < 10^d) : (decimal n).length ≤ d := by
  simpa only [decimal, List.length_reverse] using (Nat.digits_length_le_iff (b := 10) (by decide) n).2 h

lemma decimal_pos {n : ℕ} (h : IsSemiprime n) : 0 < (decimal n).length := by
  have hn : n ≠ 0 := by rintro rfl; simp [IsSemiprime] at h
  simp only [decimal, List.length_reverse, List.length_pos_iff]
  exact Nat.digits_ne_nil_iff_ne_zero.mpr hn

lemma decimal_digits {n a : ℕ} (h : a ∈ decimal n) : a < 10 :=
  Nat.digits_lt_base (by decide) (List.mem_reverse.mp h)

lemma decimal_inj : Function.Injective decimal := fun _ _ h =>
  Nat.digits.injective 10 (List.reverse_injective h)

lemma digitsBelow_zero : digitsBelow 0 = [] := by simp [digitsBelow, nums]

lemma digitsBelow_succ (n : ℕ) : digitsBelow (n+1) = digitsBelow n ++ (if IsSemiprime n then decimal n else []) := by
  by_cases h : IsSemiprime n <;> simp [digitsBelow, nums, List.range_succ, h]

lemma digitsBelow_prefix {a b : ℕ} (h : a ≤ b) : digitsBelow a <+: digitsBelow b := by
  induction b, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ n hn ih => rw [digitsBelow_succ]; exact ih.trans (List.prefix_append _ _)

lemma digitsBelow_len (n : ℕ) : ((range n).filter IsSemiprime).card ≤ (digitsBelow n).length := by
  have hlen : (nums n).length = ((range n).filter IsSemiprime).card := rfl
  rw [← hlen]
  have hh : ∀ a ∈ nums n, 0 < (decimal a).length := by
    intro a ha
    exact decimal_pos (by simpa [nums] using (List.mem_filter.mp ha).2)
  unfold digitsBelow
  clear hlen
  generalize nums n = l at *
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    have ha := hh a (by simp)
    have h' := ih (fun b hb => hh b (by simp [hb]))
    omega

lemma below_monotone : Monotone (fun n => (digitsBelow n).length) :=
  fun _ _ h => (digitsBelow_prefix h).length_le

lemma below_strict {a b p : ℕ} (ha : a ≤ p) (hb : p < b) (hp : IsSemiprime p) :
    (digitsBelow a).length < (digitsBelow b).length := by
  apply lt_of_le_of_lt (below_monotone ha)
  apply lt_of_lt_of_le _ (below_monotone (Nat.succ_le_of_lt hb))
  change (digitsBelow p).length < (digitsBelow (p+1)).length
  rw [digitsBelow_succ, if_pos hp, List.length_append]
  have := decimal_pos hp
  omega

lemma below_dyadic (i : ℕ) : i < (digitsBelow (2^(i+2)+1)).length := by
  induction i with
  | zero =>
    simpa [digitsBelow_zero] using below_strict (a := 0) (b := 5) (p := 4) (by decide) (by decide) (semidouble Nat.prime_two)
  | succ i ih =>
    obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (2^(i+1)) (by positivity)
    simp only [pow_succ] at hl hu ih ⊢
    have h := below_strict (a := 2^i*2*2+1) (b := 2^i*2*2*2+1) (p := 2*p) (by omega) (by omega) (semidouble hp)
    omega

lemma digit_eq_below {n i : ℕ} (hi : i < (digitsBelow n).length) : digit i = (digitsBelow n).getD i 0 := by
  change (digitsBelow (2^(i+2)+1)).getD i 0 = _
  have hp {a b : ℕ} (h : a ≤ b) (h' : i < (digitsBelow a).length) :
      (digitsBelow a).getD i 0 = (digitsBelow b).getD i 0 := by
    obtain ⟨c,hc⟩ := digitsBelow_prefix h
    rw [← hc]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append, h']
  rcases le_total (2^(i+2)+1) n with h|h
  · exact hp h (below_dyadic i)
  · exact (hp h hi).symm

lemma minimal_cut (N : ℕ) (hN : 0 < N) : ∃ n, (digitsBelow n).length < N ∧ N ≤ (digitsBelow (n+1)).length := by
  have hex : ∃ n, N ≤ (digitsBelow n).length := ⟨_, (below_dyadic N).le⟩
  let m := Nat.find hex
  have hm' : N ≤ (digitsBelow m).length := Nat.find_spec hex
  have hlt : 0 < m := by
    by_contra! h
    have he : m = 0 := by omega
    rw [he, digitsBelow_zero] at hm'
    simp at hm'
    omega
  refine ⟨m-1, lt_of_not_ge (Nat.find_min hex (by omega : m-1 < m)), ?_⟩
  rwa [Nat.sub_add_cancel (by omega)]

lemma lower_log {j n : ℕ} (hj : 1 ≤ j) (hn : 10^j ≤ n) :
    (10:ℝ)^j / (10 * (4*(j:ℝ)+1)) ≤ (digitsBelow n).length := by
  let m := 10^(j-1)
  have hmp : 0 < m := by dsimp [m]; positivity
  have he : 10*m = 10^j := by
    dsimp [m]
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hj]
  have hm : 2*m ≤ 2^(4*j+1) := by
    have h : m ≤ (16:ℕ)^j := calc
      _ ≤ (10:ℕ)^j := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := Nat.pow_le_pow_left (by decide) _
    rw [pow_succ, pow_mul]
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right 2 h
  have h := (semilow hmp hm (by omega : 4*m < n)).trans (Nat.mul_le_mul_left _ (digitsBelow_len n))
  have h' : (m:ℝ) ≤ (4*(j:ℝ)+1)*(digitsBelow n).length := by exact_mod_cast h
  have he' : (10:ℝ)*m = 10^j := by exact_mod_cast he
  rw [← he', div_le_iff₀ (by positivity)]
  nlinarith

def words (n : ℕ) : Finset (List ℕ) :=
  univ.image (fun f : Fin n → Fin 10 => List.ofFn (fun i => (f i).val))

lemma words_mem {n : ℕ} {l : List ℕ} : l ∈ words n ↔ l.length = n ∧ ∀ a ∈ l, a < 10 := by
  constructor
  · intro hm
    obtain ⟨f, -, rfl⟩ := mem_image.mp hm
    simp only [List.length_ofFn, true_and, List.mem_ofFn]
    rintro a ⟨i, rfl⟩
    exact (f i).isLt
  · rintro ⟨rfl, h⟩
    refine mem_image.mpr ⟨fun i => ⟨l[i], h _ (List.getElem_mem _)⟩, mem_univ _, ?_⟩
    simp [List.ofFn_getElem]

lemma words_card (n : ℕ) : (words n).card = 10^n := by
  unfold words
  rw [Finset.card_image_of_injective]
  · simp
  · intro f g h
    funext i
    apply Fin.ext
    have hh := congrArg (fun l : List ℕ => l.getD i.val 0) h
    simpa [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt] using hh

lemma words_sum_append (a b : ℕ) (f : List ℕ → ℝ) :
    ∑ l ∈ words (a+b), f l = ∑ l ∈ words a, ∑ r ∈ words b, f (l++r) := by
  rw [← Finset.sum_product (f := fun p : List ℕ × List ℕ => f (p.1 ++ p.2))]
  symm
  apply Finset.sum_bij (fun (p : List ℕ × List ℕ) _ => p.1 ++ p.2)
  · intro p hp
    obtain ⟨hl,hr⟩ := mem_product.mp hp
    rw [words_mem] at hl hr ⊢
    simpa [hl.1, hr.1, List.mem_append, or_imp, forall_and] using And.intro hl.2 hr.2
  · rintro ⟨l,r⟩ hp ⟨l',r'⟩ hp' he
    have h₁ := (words_mem.mp (mem_product.mp hp).1).1
    have h₂ := (words_mem.mp (mem_product.mp hp').1).1
    have hl := congrArg (List.take a) he
    change l ++ r = l' ++ r' at he
    have hl' : l = l' := by simpa [List.take_append, h₁, h₂] using hl
    subst l'
    simpa using he
  · intro l hl
    obtain ⟨hle, hm⟩ := words_mem.mp hl
    refine ⟨(l.take a, l.drop a), mem_product.mpr ⟨words_mem.mpr ?_, words_mem.mpr ?_⟩,
      List.take_append_drop _ _⟩
    · exact ⟨by simp [hle], fun _ h => hm _ (List.mem_of_mem_take h)⟩
    · exact ⟨by simp [hle], fun _ h => hm _ (List.mem_of_mem_drop h)⟩
  · intros
    rfl

def hit (w l : List ℕ) (i : ℕ) : ℕ := if (l.drop i).take w.length = w then 1 else 0
def occ (w l : List ℕ) : ℕ := ∑ i ∈ range l.length, hit w l i

lemma hit_le (w l : List ℕ) (i : ℕ) : hit w l i ≤ 1 := by simp [hit]; split <;> omega

lemma hit_zero {w l : List ℕ} {i : ℕ} (hi : l.length < i+w.length) (hk : 0 < w.length) : hit w l i = 0 := by
  apply if_neg
  intro h
  have e := congrArg List.length h
  simp only [List.length_take, List.length_drop] at e
  omega

lemma hit_append_same {w l r : List ℕ} {i : ℕ} (hi : i+w.length ≤ l.length) :
    hit w (l++r) i = hit w l i := by
  unfold hit
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
  simpa only [List.length_drop] using (show w.length ≤ l.length - i by omega)

lemma hit_append_right (w l r : List ℕ) (j : ℕ) : hit w (l++r) (l.length+j) = hit w r j := by
  rw [hit, List.drop_append, List.drop_eq_nil_of_le (by omega)]
  simp [hit]

lemma sums_compare {f g : ℕ → ℕ} {L N k : ℕ} (hLN : L ≤ N)
    (hf : ∀ i, f i ≤ 1) (hg : ∀ i < L, g i ≤ f i) (he : ∀ i, i+k ≤ L → f i = g i) :
    (∑ i ∈ range L, g i) ≤ (∑ i ∈ range N, f i) ∧
      (∑ i ∈ range N, f i) ≤ (∑ i ∈ range L, g i) + (N-L) + k := by
  have hlo : ∑ i ∈ range L, g i ≤ ∑ i ∈ range L, f i := sum_le_sum fun i hi => hg i (mem_range.mp hi)
  have hh (d e : ℕ) : ∑ i ∈ range e, f (d+i) ≤ e :=
    (sum_le_sum (fun i _ => hf (d+i))).trans_eq (by simp)
  have hhi : ∑ i ∈ range L, f i ≤ ∑ i ∈ range L, g i + k := by
    let d := L-k
    have hd : d+min L k = L := by dsimp [d]; omega
    rw [← hd, sum_range_add, sum_range_add]
    have hfirst : ∑ i ∈ range d, f i = ∑ i ∈ range d, g i := by
      apply sum_congr rfl
      intro i hi
      apply he
      have := mem_range.mp hi
      dsimp [d] at *
      omega
    have hlast := hh d (min L k)
    omega
  have hsplit : ∑ i ∈ range N, f i = (∑ i ∈ range L, f i) + ∑ i ∈ range (N-L), f (L+i) := by
    conv_lhs => rw [← Nat.add_sub_of_le hLN, sum_range_add]
  rw [hsplit]
  have hlast := hh L (N-L)
  omega

lemma occ_append_bounds (w l r : List ℕ) :
    occ w l + occ w r ≤ occ w (l++r) ∧ occ w (l++r) ≤ occ w l + occ w r + w.length := by
  unfold occ
  simp only [List.length_append, Finset.sum_range_add, hit_append_right]
  have h := sums_compare (L := l.length) (N := l.length) (k := w.length) le_rfl
    (hit_le w (l++r)) (g := hit w l) (fun i hi => by
      by_cases h : i+w.length ≤ l.length
      · rw [hit_append_same h]
      · rw [hit_zero (by omega) (by omega)]; exact Nat.zero_le _) (fun _ => hit_append_same)
  omega

lemma hit_expect {w : List ℕ} {d i : ℕ} (hw : ∀ a ∈ w, a < 10) (hi : i + w.length ≤ d) :
    ∑ l ∈ words d, (hit w l i : ℝ) = 10 ^ (d-w.length) := by
  let b := d-i-w.length
  have he : d = i + (w.length + b) := by dsimp [b]; omega
  rw [he, words_sum_append]
  simp_rw [words_sum_append w.length b]
  have hht (l v r : List ℕ) (hl : l.length = i) (hv : v.length = w.length) :
      hit w (l++(v++r)) i = if v = w then 1 else 0 := by
    rw [← hl]
    simp [hit, ← hv]
  have hs : (∑ l ∈ words i, ∑ v ∈ words w.length, ∑ r ∈ words b, (hit w (l ++ (v ++ r)) i : ℝ)) =
      ∑ _l ∈ words i, ∑ v ∈ words w.length, ∑ _r ∈ words b, (if v = w then 1 else 0 : ℝ) := by
    apply sum_congr rfl
    intro l hl
    apply sum_congr rfl
    intro v hv
    apply sum_congr rfl
    intro r hr
    rw [hht l v r (words_mem.mp hl).1 (words_mem.mp hv).1]
    split <;> simp_all
  rw [hs]
  have hh : w ∈ words w.length := words_mem.mpr ⟨rfl,hw⟩
  have hb : i+(w.length+b)-w.length = i+b := by omega
  simp [words_card, sum_ite_eq', hh, ← pow_add, hb]

lemma occ_expect {w : List ℕ} (hk : 0 < w.length) {d : ℕ} (hd : w.length ≤ d)
    (hw : ∀ a ∈ w, a < 10) :
    ∑ l ∈ words d, (occ w l : ℝ) = (d+1 - w.length : ℕ) * (10:ℝ)^(d-w.length) := by
  simp_rw [occ, Nat.cast_sum]
  calc
    _ = ∑ l ∈ words d, ∑ i ∈ range d, (hit w l i : ℝ) := by
      apply sum_congr rfl
      intro l hl
      rw [(words_mem.mp hl).1]
    _ = ∑ i ∈ range d, ∑ l ∈ words d, (hit w l i : ℝ) := sum_comm
    _ = ∑ i ∈ range (d+1-w.length), ∑ l ∈ words d, (hit w l i : ℝ) := by
      symm
      refine sum_subset (range_mono (by omega)) ?_
      intro i hi hi'
      apply sum_eq_zero
      intro l hl
      rw [hit_zero (by have := (words_mem.mp hl).1; simp only [mem_range] at hi hi'; omega) hk, Nat.cast_zero]
    _ = ∑ _i ∈ range (d+1-w.length), (10:ℝ)^(d-w.length) := by
      apply sum_congr rfl
      intro i hi
      exact hit_expect hw (by have := mem_range.mp hi; omega)
    _ = _ := by simp [nsmul_eq_mul]

noncomputable abbrev q (w : List ℕ) : ℝ := 1 / (10:ℝ)^w.length
noncomputable def sc (w : List ℕ) (s : ℝ) (l : List ℕ) : ℝ :=
  s * ((occ w l : ℝ) - q w * l.length) + w.length

lemma q_le (w : List ℕ) : q w ≤ 1 := by
  simpa [q] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 10) (n := w.length))

lemma score_subadd (w l r : List ℕ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    sc w s (l++r) ≤ sc w s l + sc w s r := by
  have h := occ_append_bounds w l r
  have h₁ : (occ w l : ℝ) + (occ w r : ℝ) ≤ occ w (l++r) := by exact_mod_cast h.1
  have h₂ : (occ w (l++r) : ℝ) ≤ (occ w l : ℝ) + (occ w r : ℝ) + w.length := by exact_mod_cast h.2
  rcases hs with rfl|rfl <;> simp [sc, List.length_append, mul_add] <;> linarith

lemma score_sum_neg {w : List ℕ} {L : ℕ} (hk : 0 < w.length) (hL : w.length ≤ L)
    {ε s : ℝ} (hs : s = 1 ∨ s = -1) (hε : 2 * w.length < ε * L) (hw : ∀ a ∈ w, a < 10) :
    ∑ l ∈ words L, (sc w s l - ε * l.length) < 0 := by
  have hq₀ : 0 ≤ q w := by positivity
  have hq₁ := q_le w
  have hp : (10:ℝ)^(L-w.length) = (10:ℝ)^L * q w := by
    have he : L-w.length+w.length = L := by omega
    rw [q, mul_one_div, eq_div_iff (by positivity), ← pow_add, he]
  have hlen' : ((L+1-w.length : ℕ) : ℝ) = L+1-w.length := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have hcard' : ((words L).card : ℝ) = 10^L := by exact_mod_cast words_card L
  have he : (∑ l ∈ words L, (sc w s l - ε*l.length)) =
      ((s * (1-(w.length : ℝ)) * q w + w.length - ε*L) * (10:ℝ)^L) := by
    calc
      _ = ∑ l ∈ words L, (s * ((occ w l : ℝ) - q w * L) + w.length - ε * L) := by
        apply sum_congr rfl
        intro l hl
        rw [sc, (words_mem.mp hl).1]
      _ = _ := by
        simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, Finset.sum_const, nsmul_eq_mul, hcard', occ_expect hk hL hw, hlen', hp]
        ring
  have hn : (1 : ℝ) ≤ w.length := by exact_mod_cast hk
  rw [he]
  apply mul_neg_of_neg_of_pos _ (by positivity)
  have hl : 0 ≤ ((w.length : ℝ) - 1) * (1 - q w) := mul_nonneg (by linarith) (by linarith)
  have hh : 0 ≤ ((w.length : ℝ) - 1) * q w := mul_nonneg (by linarith) hq₀
  rcases hs with rfl|rfl <;> simp only [one_mul, neg_one_mul] <;> linarith only [hh,hl,hε]

lemma exp_sum_drop {α : Type} (S : Finset α) (f : α → ℝ) (h : ∑ i ∈ S, f i < 0) :
    ∃ t > 0, ∑ i ∈ S, Real.exp (t * f i) < (S.card : ℝ) := by
  let F := fun t => ∑ i ∈ S, Real.exp (t * f i)
  have hd : HasDerivAt F (∑ i ∈ S, f i) 0 := by
    apply HasDerivAt.fun_sum
    intro i hi
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (f i)).exp
  have ht : Tendsto (fun t : ℝ => (F t - F 0) / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ i ∈ S, f i)) := by
    apply (show Tendsto (fun t : ℝ => slope F 0 t) (nhdsWithin 0 (Set.Ioi 0)) _ from
      hd.tendsto_slope.mono_left (nhdsWithin_mono _ (by intro t ht; simp_all; linarith))).congr'
    exact Eventually.of_forall (fun t => by simp [slope, div_eq_mul_inv, mul_comm])
  obtain ⟨t,ht⟩ := ((ht.eventually (gt_mem_nhds h)).and self_mem_nhdsWithin).exists
  have hp : 0 < t := ht.2
  have hf : F t < F 0 := by
    rcases div_neg_iff.mp ht.1 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> linarith
  refine ⟨t,hp,?_⟩
  simpa [F] using hf

lemma submul_exponential (M : ℕ → ℝ) (hM : ∀ n, 0 ≤ M n)
    (hm : ∀ a b, M (a+b) ≤ M a * M b) {L : ℕ} (hL : 0 < L) (hl : M L < 10 ^ L) :
    ∃ C r : ℝ, 0 ≤ C ∧ 1 ≤ r ∧ r < 10 ∧ ∀ d, M d ≤ C * r^d := by
  let r := max 1 ((M L) ^ ((L : ℝ)⁻¹))
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  have hr : 1 ≤ r := le_max_left _ _
  have hb : ((M L) ^ ((L : ℝ)⁻¹)) ^ L = M L := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hM L), inv_mul_cancel₀ hLp.ne', Real.rpow_one]
  have hrt : r < 10 := by
    apply max_lt (by norm_num)
    by_contra! h
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) h L
    rw [hb] at this
    linarith
  have hrl : M L ≤ r^L := by
    rw [← hb]
    exact pow_le_pow_left₀ (Real.rpow_nonneg (hM L) _) (le_max_right _ _) _
  let C := ∑ i ∈ range L, M i
  have hC : 0 ≤ C := sum_nonneg (fun i _ => hM i)
  refine ⟨C,r,hC,hr,hrt,?_⟩
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : d < L
    · exact (single_le_sum (fun i _ => hM i) (mem_range.mpr h)).trans (le_mul_of_one_le_right hC (one_le_pow₀ hr))
    · have he : d-L+L = d := by omega
      have hlt : d-L < d := by omega
      calc
        M d = M (d-L+L) := congrArg M he.symm
        _ ≤ M (d-L) * M L := hm _ _
        _ ≤ (C*r^(d-L))*(r^L) := mul_le_mul (ih _ hlt) hrl (hM L) (by positivity)
        _ = C*r^d := by rw [mul_assoc, ← pow_add, he]

lemma moment_bound {w : List ℕ} (hk : 0 < w.length) (hw : ∀ a ∈ w, a < 10)
    {s ε : ℝ} (hs : s = 1 ∨ s = -1) (hε : 0 < ε) :
    ∃ t C r : ℝ, 0 < t ∧ 0 ≤ C ∧ 1 ≤ r ∧ r < 10 ∧
      ∀ d, ∑ l ∈ words d, Real.exp (t*(sc w s l-ε*l.length)) ≤ C*r^d := by
  obtain ⟨L,hL⟩ := exists_nat_gt (max (w.length : ℝ) ((2*w.length : ℝ) / ε))
  have hkL : w.length ≤ L := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hL).le
  have hL' : 2 * w.length < ε * L := by
    rw [mul_comm ε]
    exact (div_lt_iff₀ hε).1 (lt_of_le_of_lt (le_max_right _ _) hL)
  let T := fun l => sc w s l - ε*l.length
  obtain ⟨t,ht,hsmall⟩ := exp_sum_drop (words L) T (score_sum_neg hk hkL hs hL' hw)
  have hsmall' : ∑ l ∈ words L, Real.exp (t*T l) < (10:ℝ)^L := by
    rw [show (10:ℝ)^L = ((words L).card:ℝ) by exact_mod_cast (words_card L).symm]
    exact hsmall
  let M := fun d => ∑ l ∈ words d, Real.exp (t*T l)
  have hM (d : ℕ) : 0 ≤ M d := sum_nonneg (fun _ _ => (Real.exp_pos _).le)
  have hm (a b : ℕ) : M (a+b) ≤ M a * M b := by
    dsimp [M]
    rw [words_sum_append a b, sum_mul]
    apply sum_le_sum
    intro l hl
    rw [mul_sum]
    apply sum_le_sum
    intro r hr
    rw [← Real.exp_add, ← mul_add]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ ht.le
    have h := score_subadd w l r hs
    dsimp [T]
    simp only [List.length_append, Nat.cast_add, mul_add]
    linarith
  obtain ⟨C,r,hC,hr,hr',hh⟩ := submul_exponential M hM hm (by omega : 0 < L) hsmall'
  exact ⟨t,C,r,ht,hC,hr,hr',hh⟩

lemma finset_sum_bound {S : Finset ℕ} {D : ℕ} (hD : ∀ n ∈ S, (decimal n).length ≤ D)
    {f : List ℕ → ℝ} (hf : ∀ l, 0 ≤ f l) :
    ∑ n ∈ S, f (decimal n) ≤ ∑ d ∈ range (D+1), ∑ l ∈ words d, f l := by
  let e (n : ℕ) : Σ _ : ℕ, List ℕ := ⟨(decimal n).length, decimal n⟩
  have he : Function.Injective e := fun a b h => decimal_inj (congrArg (fun (p : Σ _ : ℕ, List ℕ) => p.2) h)
  rw [Finset.sum_sigma' (range (D+1)) words (fun _ l => f l)]
  have hmap : S.image e ⊆ (range (D+1)).sigma words := by
    intro l hl
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hl
    change (⟨(decimal n).length, decimal n⟩ : Σ _ : ℕ, List ℕ) ∈ _
    exact Finset.mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hD n hn)), words_mem.mpr ⟨rfl, fun _ => decimal_digits⟩⟩
  calc
    _ = ∑ p ∈ S.image e, f p.2 := (Finset.sum_image (f := fun p => f p.2) (fun _ _ _ _ h => he h)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hmap (fun p _ _ => hf p.2)

lemma prefix_est {w : List ℕ} {s ε t C r : ℝ} (hs : s = 1 ∨ s = -1)
    (ht : 0 < t) (hC : 0 ≤ C) (hr : 1 ≤ r)
    (hM : ∀ d, ∑ l ∈ words d, Real.exp (t*(sc w s l-ε*l.length)) ≤ C*r^d)
    {n D : ℕ} (hn : n < 10^D) :
    s*((occ w (digitsBelow n) : ℝ)-q w*(digitsBelow n).length) ≤
      ε*(digitsBelow n).length + ((D:ℝ)+1)*(C/t)*r^D := by
  let f := fun l => Real.exp (t*(sc w s l-ε*l.length))
  have hf (l : List ℕ) : sc w s l ≤ ε*l.length + f l/t := by
    have h := Real.add_one_le_exp (t*(sc w s l-ε*l.length))
    have h' : sc w s l - ε*l.length ≤ f l / t := (le_div_iff₀ ht).2 (by dsimp [f]; linarith)
    linarith
  have hpre (m : ℕ) : s*((occ w (digitsBelow m) : ℝ)-q w*(digitsBelow m).length) ≤
      ε*(digitsBelow m).length + (∑ a ∈ (range m).filter IsSemiprime, f (decimal a))/t := by
    induction m with
    | zero => simp [digitsBelow_zero, occ]
    | succ m ih =>
      rw [digitsBelow_succ, Finset.range_add_one, filter_insert]
      by_cases h : IsSemiprime m
      · simp only [if_pos h, List.length_append, Nat.cast_add, sum_insert (show m ∉ (range m).filter IsSemiprime by simp)]
        have he := score_subadd w (digitsBelow m) (decimal m) hs
        have hh := hf (decimal m)
        simp only [sc, List.length_append, Nat.cast_add, mul_add] at he
        simp only [sc] at hh
        rw [add_div]
        linarith
      · simpa [h] using ih
  have hsum : ∑ a ∈ (range n).filter IsSemiprime, f (decimal a) ≤ ((D:ℝ)+1)*C*r^D := by
    calc
      _ ≤ ∑ d ∈ range (D+1), ∑ l ∈ words d, f l := finset_sum_bound (fun a ha =>
        decimal_len_le ((mem_range.mp (mem_filter.mp ha).1).trans hn)) (fun l => (Real.exp_pos _).le)
      _ ≤ ∑ _d ∈ range (D+1), C*r^D := by
        apply sum_le_sum
        intro d hd
        exact (hM d).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by have := mem_range.mp hd; omega)) hC)
      _ = _ := by simp [nsmul_eq_mul, mul_assoc]
  have hdiv := div_le_div_of_nonneg_right hsum ht.le
  calc
    _ ≤ _ := hpre n
    _ ≤ ε*(digitsBelow n).length + (((D:ℝ)+1)*C*r^D)/t := add_le_add le_rfl hdiv
    _ = _ := by ring

lemma tiny_fraction {C r t : ℝ} (hC : 0 ≤ C) (hr : 1 ≤ r) (hrt : r < 10) (ht : 0 < t) (k : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j : ℕ in atTop, ((j:ℝ)+2) * (C/t) * r^(j+1) + ((j:ℝ)+1) + k <
      δ * ((10:ℝ)^j / (10 * (4*(j:ℝ)+1))) := by
  let A := 30*(C/t)+2+k
  have h₁ := tendsto_pow_const_mul_const_pow_of_lt_one 2 (by positivity : 0 ≤ r/10) (by linarith : r/10 < 1)
  have h : ∀ᶠ j : ℕ in atTop, (50 * A) * ((j:ℝ)^2*(r/10)^j) < δ := by
    have hi := h₁.const_mul (50*A)
    rw [mul_zero] at hi
    exact hi.eventually (gt_mem_nhds hδ)
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with j hj hj₁
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj₁
  have hp : 0 < (10:ℝ)^j := by positivity
  have hp' : 1 ≤ r^j := one_le_pow₀ hr
  have hct : 0 ≤ C/t := by positivity
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc] at hj
  have hJ := (div_lt_iff₀ hp).1 hj
  rw [← mul_div_assoc δ ((10:ℝ)^j), lt_div_iff₀ (by positivity : (0:ℝ) < 10 * (4*(j:ℝ)+1)), pow_succ]
  apply lt_of_le_of_lt _ hJ
  have hA : ((j:ℝ)+2) * (C/t) * (r^j*r) + ((j:ℝ)+1) + k ≤ A*(j*r^j) := by
    have h1 : (j:ℝ)+2 ≤ 3*j := by linarith
    have h2 : (j:ℝ)+1 ≤ 2*(j*r^j) := (show (j:ℝ)+1 ≤ 2*j by linarith).trans (by
      rw [← mul_assoc]
      exact le_mul_of_one_le_right (by positivity) hp')
    have h3 : (k:ℝ) ≤ k*(j*r^j) := le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hj' hp')
    have h4 : ((j:ℝ)+2) * (C/t) * (r^j*r) ≤ 30*(C/t)*(j*r^j) := by
      calc
        _ ≤ (3*(j:ℝ)) * (C/t) * (r^j*10) := mul_le_mul (mul_le_mul_of_nonneg_right h1 hct) (mul_le_mul_of_nonneg_left hrt.le (by positivity)) (by positivity) (by positivity)
        _ = _ := by ring
    dsimp [A]
    linarith
  calc
    _ ≤ (A*(j*r^j))*(50*j) := by
      apply mul_le_mul hA (by linarith) <;> positivity
    _ = _ := by ring

def word {k : ℕ} (w : Fin k → Fin 10) : List ℕ := List.ofFn fun j => (w j).val

lemma word_match {k : ℕ} (w : Fin k → Fin 10) {l : List ℕ} {i : ℕ} (hi : i+k ≤ l.length) :
    ((l.drop i).take k = word w) ↔ ∀ j : Fin k, l.getD (i+j.val) 0 = (w j).val := by
  have hl : ((l.drop i).take k).length = k := by simp; omega
  have ha (j : ℕ) (hj : j < k) :
      ((l.drop i).take k)[j]'(by omega) = l.getD (i+j) 0 := by
    have hb : i+j < l.length := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, List.getElem_take, List.getElem_drop]
  constructor
  · intro he j
    rw [← ha j j.isLt]
    simp [he, word]
  · intro he
    apply List.ext_getElem (by simp [hl, word])
    intro j hj hj'
    have hh : j < k := by omega
    rw [ha j hh, he ⟨j,hh⟩]
    simp [word]

lemma block_bounds {k : ℕ} (hk : 0 < k) (w : Fin k → Fin 10) {n N : ℕ}
    (hN : (digitsBelow n).length ≤ N) :
    occ (word w) (digitsBelow n) ≤ blockCount k w N ∧
      blockCount k w N ≤ occ (word w) (digitsBelow n) + (N-(digitsBelow n).length) + k := by
  let f (i : ℕ) : ℕ := if ∀ j : Fin k, digit (i+j.val) = (w j).val then 1 else 0
  have hf : blockCount k w N = ∑ i ∈ range N, f i := by simp [f, blockCount]
  have hlen : (word w).length = k := List.length_ofFn
  have he (i : ℕ) (hi : i+k ≤ (digitsBelow n).length) : f i = hit (word w) (digitsBelow n) i := by
    have hEq : (∀ j : Fin k, digit (i+j.val) = (w j).val) ↔
        ((digitsBelow n).drop i).take (word w).length = word w := by
      rw [hlen, word_match w hi]
      apply forall_congr'
      intro j
      rw [digit_eq_below (n := n) (by have := j.isLt; omega)]
    simp only [f, hit, hEq]
  rw [hf]
  exact sums_compare hN (fun i => by dsimp [f]; split <;> omega)
    (fun i hi => by
      by_cases h : i+k ≤ (digitsBelow n).length
      · rw [he i h]
      · rw [hit_zero (by omega) (by omega)]; exact Nat.zero_le _) he

lemma signed_est {u : ℝ} (hq : 0 ≤ u) (hq' : u ≤ 1) {s : ℝ} (hs : s=1 ∨ s = -1)
    {B O N L k D : ℕ} (hN : L ≤ N) (hD : N ≤ L + D)
    (hlo : O ≤ B) (hhi : B ≤ O + (N-L) + k) :
    s * ((B:ℝ)-u*N) ≤ s * ((O:ℝ)-u*L) + D + k := by
  have h1 : (O:ℝ) ≤ B := by exact_mod_cast hlo
  have h2 : (B:ℝ) ≤ O + ((N:ℝ)-L) + k := by
    have h : (B:ℝ) ≤ ((O + (N-L) + k : ℕ) : ℝ) := by exact_mod_cast hhi
    simpa only [Nat.cast_add, Nat.cast_sub hN] using h
  have h3 : (L:ℝ) ≤ N := by exact_mod_cast hN
  have h4 : (N:ℝ) ≤ L+D := by exact_mod_cast hD
  have h5 := mul_nonneg hq (sub_nonneg.mpr h3)
  have h6 := mul_nonneg (sub_nonneg.mpr hq') (sub_nonneg.mpr h3)
  rcases hs with rfl|rfl <;> simp only [one_mul, neg_one_mul] <;> nlinarith

lemma limit_signed {B : ℕ → ℕ} {u : ℝ}
    (h : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ δ > 0, ∀ᶠ N : ℕ in atTop, s*((B N : ℝ)-u*N) < δ*N) :
    Tendsto (fun N : ℕ => (B N : ℝ)/N) atTop (nhds u) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h 1 (Or.inl rfl) ε hε, h (-1) (Or.inr rfl) ε hε, eventually_ge_atTop (1 : ℕ)] with N hu hl hN
  have hNp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [Real.dist_eq, abs_lt]
  simp only [one_mul, neg_one_mul] at hu hl
  constructor
  · have hh : u - ε < (B N : ℝ) / N := (lt_div_iff₀ hNp).2 (by linarith)
    linarith
  · have hh : (B N : ℝ) / N < u+ε := (div_lt_iff₀ hNp).2 (by linarith)
    linarith

end OMA

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a129112.main := by
  intro k w
  by_cases hk : k = 0
  · subst k
    have h (N : ℕ) : blockCount 0 w N = N := by simp [blockCount]
    simp only [h, pow_zero, div_one]
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1)).congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    rw [div_self (by exact_mod_cast (show N ≠ 0 by omega))]
  have hkp : 0 < k := Nat.pos_of_ne_zero hk
  let v := word w
  have hv : v.length = k := List.length_ofFn
  have hvd : ∀ a ∈ v, a < 10 := by
    dsimp [v,word]
    simp only [List.mem_ofFn]
    rintro _ ⟨i,rfl⟩
    exact (w i).isLt
  have hq : q v = 1 / (10:ℝ)^k := by unfold q; rw [hv]
  rw [← hq]
  apply limit_signed
  intro s hs δ hδ
  let ε := δ/2
  have hε : 0 < ε := by positivity
  obtain ⟨t,C,r,ht,hC,hr,hrt,hM⟩ := moment_bound (by omega : 0 < v.length) hvd hs hε
  have htail := tiny_fraction hC hr hrt ht k hε
  rw [eventually_atTop] at htail
  obtain ⟨J,hJ⟩ := htail
  let K := max 1 J
  filter_upwards [eventually_ge_atTop ((digitsBelow (10^K)).length+1)] with N hN
  have hpN : 0 < N := by omega
  obtain ⟨n,hn₁,hn₂⟩ := minimal_cut N hpN
  have hkn : 10^K ≤ n := by
    by_contra! h
    have h' : n+1 ≤ 10^K := by omega
    have he := below_monotone h'
    change (digitsBelow (n+1)).length ≤ (digitsBelow (10^K)).length at he
    omega
  let j := Nat.log 10 n
  have hjK : K ≤ j := Nat.le_log_of_pow_le (by decide) hkn
  have hj₁ : 1 ≤ j := (le_max_left 1 J).trans hjK
  have hjJ : J ≤ j := (le_max_right 1 J).trans hjK
  have hn0 : n ≠ 0 := by
    have h : 0 < (10:ℕ)^K := by positivity
    omega
  have hp : (10:ℕ)^j ≤ n := Nat.pow_log_le_self 10 hn0
  have hnp : n < 10^(j+1) := Nat.lt_pow_succ_log_self (by decide) n
  have hstep : N ≤ (digitsBelow n).length+(j+1) := hn₂.trans (by
    rw [digitsBelow_succ, List.length_append]
    gcongr
    split
    · exact decimal_len_le hnp
    · simp)
  have hb := block_bounds hkp w hn₁.le
  have hsgn := signed_est (u := q v) (by positivity) (q_le v) hs hn₁.le hstep hb.1 hb.2
  have he := prefix_est (w := v) hs ht hC hr hM hnp
  have hlo := lower_log hj₁ hp
  have hh : ((j:ℝ)+2)*(C/t)*r^(j+1)+((j:ℝ)+1)+k < ε*(N:ℝ) :=
    (hJ j hjJ).trans_le (mul_le_mul_of_nonneg_left (hlo.trans (by exact_mod_cast hn₁.le)) hε.le)
  have hlen' : ((digitsBelow n).length : ℝ) ≤ N := by exact_mod_cast hn₁.le
  have hmon := mul_le_mul_of_nonneg_left hlen' hε.le
  push_cast at he hsgn
  change s * ((blockCount k w N : ℝ) - q v * N) < δ*N
  have hsgn' : s * ((blockCount k w N : ℝ) - q v * N) ≤
      s * ((occ v (digitsBelow n) : ℝ) - q v * (digitsBelow n).length) + ((j:ℝ)+1)+k := hsgn
  dsimp [ε] at he hh hmon
  linarith only [he, hsgn', hh, hmon]
