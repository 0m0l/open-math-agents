import OMAReductions.R_Erdos470_erdos_470_parts_ii_R3_H2_R2
import Mathlib

-- Credit: @William7743
/-!
Use the upper branch of @parton69's moving windows. Set z = 2^(10t)
and x = z^3. On 3 ≤ c < z the first polynomial decreases strictly
while the second increases strictly. Their ranges lie just above z^9
and z^12, with widths at most 2z^6 and 2z^10, respectively.

For c = 157 mod 462 both values are 3 mod 7 and are 9 and 8 mod 11.
This rules out squares, cubes, fourth and fifth powers. For k ≥ 6,
each interval contains at most one kth power. The general spacing
and counting result H1 is proved below by upper_arithmetic.

It suffices that a sum of products of von Mangoldt weights exceed
2M log(2^M)^2 for M = 150t at unbounded t. This is a cubic threshold
in t. H2 is an open sufficient condition on this narrower family.
-/

namespace OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R2_H2_R3
open Finset ArithmeticFunction
open scoped Classical

/-- A spacing bound for the exceptional (nonprime) support of the
von Mangoldt function in short intervals. -/
def H1 : Prop :=
  ∀ A B L M : ℕ, L * B ≤ A → L ≤ B ^ 5 → ∀ S : Finset ℕ,
    (∀ n ∈ S, A < n ∧ n ≤ A + 2 * L ∧ n < 2 ^ M ∧
      n % 7 = 3 ∧ (n % 11 = 8 ∨ n % 11 = 9) ∧ ¬ n.Prime ∧ IsPrimePow n) →
    S.card ≤ M

/-- Open upper-branch correlation estimate along a fixed progression. -/
def H2 : Prop :=
  ∀ J : ℕ, ∃ t : ℕ, J ≤ t ∧ 1 ≤ t ∧
    let z := 2 ^ (10*t)
    let x := z ^ 3
    let P := fun c : ℕ => x^3+x^2+c^3+c^2-((c+1)*x+c)
    let Q := fun c : ℕ => (x+c)*(P c+1)+1
    let S := (Ico 3 z).filter fun c => c % 462 = 157
    let M := 150 * t
    ((2*M : ℕ) : ℝ) * Real.log ((2^M : ℕ) : ℝ)^2 <
      ∑ c ∈ S, Λ (P c) * Λ (Q c)

theorem exponent_lower {n a k : ℕ} (h7 : n % 7 = 3)
    (h11 : n % 11 = 8 ∨ n % 11 = 9) (hn : ¬ n.Prime)
    (ha : a.Prime) (hk : 0 < k) (e : a ^ k = n) : 6 ≤ k := by
  subst n
  by_contra! h
  interval_cases k
  · exact hn (by simpa using ha)
  · rw [Nat.pow_mod] at h7
    have hlt := Nat.mod_lt a (by decide : 0 < 7)
    generalize a % 7 = r at h7 hlt
    interval_cases r <;> norm_num at h7
  · rw [Nat.pow_mod] at h7
    have hlt := Nat.mod_lt a (by decide : 0 < 7)
    generalize a % 7 = r at h7 hlt
    interval_cases r <;> norm_num at h7
  · rw [Nat.pow_mod] at h7
    have hlt := Nat.mod_lt a (by decide : 0 < 7)
    generalize a % 7 = r at h7 hlt
    interval_cases r <;> norm_num at h7
  · rw [Nat.pow_mod] at h11
    have hlt := Nat.mod_lt a (by decide : 0 < 11)
    generalize a % 11 = r at h11 hlt
    interval_cases r <;> norm_num at h11

theorem spacing {A B L a b k : ℕ} (ha : 0 < a) (hab : a < b) (hk : 6 ≤ k)
    (hl : L * B ≤ A) (hw : L ≤ B ^ 5) (lo : A < a ^ k) : A + 2 * L < b ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have large : L ≤ a ^ (5+j) := by
    rcases le_total a B with h | h
    · by_contra! h'
      have z := Nat.mul_le_mul h'.le h
      rw [show 6+j = 5+j+1 by omega, pow_succ] at lo
      omega
    · exact hw.trans ((Nat.pow_le_pow_left h 5).trans (Nat.pow_le_pow_right ha (by omega)))
  calc
    A + 2 * L < a ^ (6+j) + 2 * a ^ (5+j) := by omega
    _ ≤ (a+1)^2 * (a+1)^(4+j) := by
      refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ a) (4+j)))
      rw [show 6+j = (4+j)+2 by omega, show 5+j = (4+j)+1 by omega, pow_add, pow_succ a (4+j)]
      nlinarith [Nat.zero_le (a^(4+j))]
    _ = (a+1)^(6+j) := by rw [← pow_add]; congr 1; omega
    _ ≤ b^(6+j) := Nat.pow_le_pow_left hab _

theorem upper_arithmetic : H1 := by
  intro A B L M hl hw S hs
  have rep (n : ℕ) (hn : n ∈ S) :
      ∃ k : ℕ, k < M ∧ 6 ≤ k ∧ ∃ a : ℕ, 0 < a ∧ a^k = n := by
    obtain ⟨_, _, hbound, h7, h11, hnp, hp⟩ := hs n hn
    obtain ⟨a,k,ha,hk,e⟩ := (isPrimePow_nat_iff n).mp hp
    refine ⟨k, ?_, exponent_lower h7 h11 hnp ha hk e, a, ha.pos, e⟩
    by_contra! h
    exact hbound.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
      ((Nat.pow_le_pow_left ha.two_le k).trans_eq e))
  choose! f hf using rep
  rw [← card_range M]
  refine card_le_card_of_injOn f (fun n hn => mem_range.mpr (hf n hn).1) ?_
  intro n hn m hm e
  obtain ⟨_, hk, a, ha, ea⟩ := hf n hn
  obtain ⟨_, _, b, hb, eb⟩ := hf m hm
  rw [← e] at eb
  have an := (hs n hn).1
  have am := (hs m hm).1
  have bn := (hs n hn).2.1
  have bm := (hs m hm).2.1
  rcases lt_trichotomy a b with h | h | h
  · exact absurd (spacing ha h hk hl hw (ea.symm ▸ an)) (not_lt.mpr (eb.symm ▸ bm))
  · exact ea.symm.trans (h ▸ eb : a ^ f n = m)
  · exact absurd (spacing hb h hk hl hw (eb.symm ▸ am)) (not_lt.mpr (ea.symm ▸ bn))

theorem bad_count (bound : H1) {A B L M : ℕ} {S : Finset ℕ} {P : ℕ → ℕ}
    (hl : L * B ≤ A) (hw : L ≤ B^5) (hinj : Set.InjOn P ↑S)
    (hp : ∀ c ∈ S, A < P c ∧ P c ≤ A + 2*L ∧ P c < 2^M ∧
      P c % 7 = 3 ∧ (P c % 11 = 8 ∨ P c % 11 = 9)) :
    (S.filter fun c => ¬ (P c).Prime ∧ IsPrimePow (P c)).card ≤ M := by
  let U := S.filter fun c => ¬ (P c).Prime ∧ IsPrimePow (P c)
  have inj : Set.InjOn P ↑U := hinj.mono fun _ h => (mem_filter.mp h).1
  change U.card ≤ M
  rw [← card_image_of_injOn inj]
  apply bound A B L M hl hw
  intro n hn
  obtain ⟨c, hc, rfl⟩ := mem_image.mp hn
  obtain ⟨hs, hu⟩ := mem_filter.mp hc
  obtain ⟨a,b,d,e,f⟩ := hp c hs
  exact ⟨a,b,d,e,f,hu⟩

theorem detect {M : ℕ} {S : Finset ℕ} {P Q : ℕ → ℕ}
    (hp : (S.filter fun c => ¬ (P c).Prime ∧ IsPrimePow (P c)).card ≤ M)
    (hq : (S.filter fun c => ¬ (Q c).Prime ∧ IsPrimePow (Q c)).card ≤ M)
    (size : ∀ c ∈ S, 0 < P c ∧ P c < 2^M ∧ 0 < Q c ∧ Q c < 2^M)
    (low : ((2*M : ℕ) : ℝ) * Real.log ((2^M : ℕ) : ℝ)^2 <
      ∑ c ∈ S, Λ (P c) * Λ (Q c)) :
    ∃ c ∈ S, (P c).Prime ∧ (Q c).Prime := by
  by_contra! none
  let U := S.filter fun c => ¬ (P c).Prime ∧ IsPrimePow (P c)
  let V := S.filter fun c => ¬ (Q c).Prime ∧ IsPrimePow (Q c)
  have sub : U ∪ V ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have small : (U ∪ V).card ≤ 2*M :=
    (card_union_le U V).trans (by rw [two_mul]; exact Nat.add_le_add hp hq)
  have log_bound (n : ℕ) (a : 0 < n) (b : n < 2^M) :
      Λ n ≤ Real.log ((2^M : ℕ) : ℝ) :=
    vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (by exact_mod_cast b.le))
  apply (not_lt_of_ge _ low)
  calc
    (∑ c ∈ S, Λ (P c) * Λ (Q c)) = ∑ c ∈ U ∪ V, Λ (P c) * Λ (Q c) := by
      symm
      apply sum_subset sub
      intro c hc hn
      by_contra h
      apply hn
      by_cases h' : (P c).Prime
      · exact mem_union_right _ (mem_filter.mpr
          ⟨hc, none c hc h', vonMangoldt_ne_zero_iff.mp (right_ne_zero_of_mul h)⟩)
      · exact mem_union_left _ (mem_filter.mpr
          ⟨hc, h', vonMangoldt_ne_zero_iff.mp (left_ne_zero_of_mul h)⟩)
    _ ≤ ∑ _c ∈ U ∪ V, Real.log ((2^M : ℕ) : ℝ)^2 := by
      apply sum_le_sum
      intro c hc
      obtain ⟨a,b,d,e⟩ := size c (sub hc)
      rw [pow_two]
      exact mul_le_mul (log_bound _ a b) (log_bound _ d e) vonMangoldt_nonneg
        (vonMangoldt_nonneg.trans (log_bound _ a b))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast small) (sq_nonneg _)

theorem window {z x c : ℕ} (hz : 10 ≤ z) (hx : x = z^3)
    (hc : 3 ≤ c) (hcz : c < z) :
    let p := x^3+x^2+c^3+c^2-((c+1)*x+c)
    let q := (x+c)*(p+1)+1
    p+(c+1)*x+c = x^3+x^2+c^3+c^2 ∧ c^3+3 ≤ x+c ∧
    x^3 < p ∧ p+1 ≤ x^3+x^2 ∧ z^12 < q ∧ q ≤ z^12+2*z^10 := by
  intro p q
  have hc3 : c^3 ≤ x := hx ▸ Nat.pow_le_pow_left hcz.le 3
  have hc2 : c^2 ≤ x := (Nat.pow_le_pow_right (by omega : 0 < c) (by decide : 2 ≤ 3)).trans hc3
  have hs : c+2 ≤ x := by nlinarith
  have lt : (c+1)*x+c < x^2 := by nlinarith
  have e : p+(c+1)*x+c = x^3+x^2+c^3+c^2 := by unfold p; omega
  have l : x^3 < p := by omega
  have u : p+1 ≤ x^3+x^2 := by nlinarith
  refine ⟨e, by omega, l, u, ?_, ?_⟩
  · have h := Nat.mul_le_mul (Nat.le_add_right x c) (show x^3 ≤ p+1 by omega)
    unfold q
    rw [hx] at *
    nlinarith only [h]
  · have h := Nat.mul_le_mul (Nat.add_le_add_left hcz.le x) u
    have h7 := Nat.pow_lt_pow_right (by omega : 1 < z) (show 7 < 9 by decide)
    have h9 : 2*z^9 ≤ z^10 := by
      rw [pow_succ z 9, mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
    unfold q
    rw [hx] at h ⊢
    nlinarith only [h, h7, h9]

theorem ordered {z x c d p r : ℕ} (hz : 10 ≤ z) (hx : x = z^3)
    (hd : d < z) (h : c < d) (hr : x^3 < r)
    (e : p+(c+1)*x+c = x^3+x^2+c^3+c^2)
    (f : r+(d+1)*x+d = x^3+x^2+d^3+d^2) :
    r < p ∧ (x+c)*(p+1)+1 < (x+d)*(r+1)+1 := by
  have hc := h.trans hd
  have big : 3*z^2+2*z < x+1 := by
    nlinarith [Nat.mul_le_mul_right (z^2) hz]
  have slope : d^2+d*c+c^2+d+c < x+1 := by
    have b := Nat.mul_le_mul hd.le hc.le
    have b' : d*c ≤ z^2 := by simpa only [sq] using b
    have u := Nat.pow_le_pow_left hd.le 2
    have v := Nat.pow_le_pow_left hc.le 2
    omega
  have room : (x+c)*(x+1) < r+1 := by
    have hc' : c ≤ x := by nlinarith
    have hx' : 4 ≤ x := by omega
    nlinarith [Nat.mul_le_mul_right (x^2) hx']
  have inc := Nat.pow_le_pow_left h.le 3
  have inc' := Nat.pow_le_pow_left h.le 2
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt h
  have hk : 0 < k+1 := by omega
  constructor
  · nlinarith only [e, f, Nat.mul_lt_mul_of_pos_left slope hk]
  · have diff : p ≤ r+(k+1)*(x+1) := by nlinarith only [e,f,inc,inc']
    nlinarith only [Nat.mul_le_mul_left (x+c) diff, Nat.mul_lt_mul_of_pos_left room hk]

theorem residues {x c p q : ℕ} (hx : x ≡ 1 [MOD 77]) (hc : c % 462 = 157)
    (ep : p+(c+1)*x+c = x^3+x^2+c^3+c^2) (eq : q = (x+c)*(p+1)+1) :
    p % 7 = 3 ∧ p % 11 = 9 ∧ q % 7 = 3 ∧ q % 11 = 8 := by
  have h : c ≡ 3 [MOD 77] :=
    ((show c ≡ 157 [MOD 462] from hc).of_dvd (by decide : 77 ∣ 462)).trans (by decide)
  have hp : p ≡ 31 [MOD 77] := by
    apply Nat.ModEq.add_right_cancel ((h.add_right 1).mul hx)
    apply Nat.ModEq.add_right_cancel h
    rw [ep]
    exact (((hx.pow 3).add (hx.pow 2)).add (h.pow 3)).add (h.pow 2)
  have hq : q ≡ 129 [MOD 77] := by
    rw [eq]
    exact ((hx.add h).mul (hp.add_right 1)).add_right 1
  exact ⟨hp.of_dvd (by decide : 7 ∣ 77), hp.of_dvd (by decide : 11 ∣ 77),
    hq.of_dvd (by decide : 7 ∣ 77), hq.of_dvd (by decide : 11 ∣ 77)⟩

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R2.H2 := by
  intro bound mass J
  obtain ⟨t, ht, ht', low⟩ := mass J
  let z := 2 ^ (10*t)
  let x := z ^ 3
  let P := fun c : ℕ => x^3+x^2+c^3+c^2-((c+1)*x+c)
  let Q := fun c : ℕ => (x+c)*(P c+1)+1
  let S := (Ico 3 z).filter fun c => c % 462 = 157
  let M := 150 * t
  have hz : 10 ≤ z := by
    exact (show 10 ≤ 2^10 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hz' : 0 < z := by omega
  have hx : x = 2^(30*t) := by
    unfold x z
    rw [← pow_mul, show 10*t*3 = 30*t by omega]
  have hm : z^15 = 2^M := by
    unfold z M
    rw [← pow_mul, show 10*t*15 = 150*t by omega]
  have hm' : x ≡ 1 [MOD 77] := by
    rw [hx, pow_mul]
    simpa using (show (2:ℕ)^30 ≡ 1 [MOD 77] by decide).pow t
  have mem (c : ℕ) (h : c ∈ S) := mem_Ico.mp (mem_filter.mp h).1
  have w (c : ℕ) (h : c ∈ S) := window hz (rfl : x = z^3) (mem c h).1 (mem c h).2
  have res (c : ℕ) (h : c ∈ S) := residues hm' (mem_filter.mp h).2
    (w c h).1 (rfl : Q c = (x+c)*(P c+1)+1)
  have order (c : ℕ) (hc : c ∈ S) (d : ℕ) (hd : d ∈ S) (h : c < d) :=
    ordered hz (rfl : x = z^3) (mem d hd).2 h (w d hd).2.2.1 (w c hc).1 (w d hd).1
  have ip : StrictAntiOn P ↑S := fun c hc d hd h => (order c hc d hd h).1
  have iq : StrictMonoOn Q ↑S := fun c hc d hd h => (order c hc d hd h).2
  have top : z^12+2*z^10 < 2^M := by
    rw [← hm]
    have h10 := Nat.pow_le_pow_right hz' (by decide : 10 ≤ 12)
    have h13 := Nat.pow_le_pow_right hz' (by decide : 13 ≤ 15)
    rw [pow_succ z 12] at h13
    nlinarith [Nat.mul_le_mul_right (z^12) hz, pow_pos hz' 12]
  have pw (c : ℕ) (hc : c ∈ S) :
      z^9 < P c ∧ P c ≤ z^9+2*z^6 ∧ P c < 2^M := by
    have a : z^9 < P c := by simpa only [P, x, ← pow_mul z] using (w c hc).2.2.1
    have b : P c+1 ≤ z^9+z^6 := by simpa only [P, x, ← pow_mul z] using (w c hc).2.2.2.1
    have h9 := Nat.pow_le_pow_right hz' (by decide : 9 ≤ 12)
    have h6 := Nat.pow_le_pow_right hz' (by decide : 6 ≤ 10)
    exact ⟨a, by omega, by omega⟩
  have qw (c : ℕ) (hc : c ∈ S) :
      z^12 < Q c ∧ Q c ≤ z^12+2*z^10 ∧ Q c < 2^M := by
    obtain ⟨a,b⟩ := (w c hc).2.2.2.2
    exact ⟨a,b,b.trans_lt top⟩
  have bp := bad_count (A := z^9) (B := z^3) (L := z^6) (M := M) bound
    (by rw [← pow_add]) (by rw [← pow_mul z 3 5]; exact Nat.pow_le_pow_right hz' (by decide : 6 ≤ 3*5))
    ip.injOn (fun c hc => ⟨(pw c hc).1, (pw c hc).2.1, (pw c hc).2.2,
      (res c hc).1, Or.inr (res c hc).2.1⟩)
  have bq := bad_count (A := z^12) (B := z^2) (L := z^10) (M := M) bound
    (by rw [← pow_add]) (by rw [← pow_mul z 2 5])
    iq.injOn (fun c hc => ⟨(qw c hc).1, (qw c hc).2.1, (qw c hc).2.2,
      (res c hc).2.2.1, Or.inl (res c hc).2.2.2⟩)
  obtain ⟨c,hc,hp,hq⟩ := detect bp bq (fun c h =>
    ⟨Nat.zero_le _ |>.trans_lt (pw c h).1, (pw c h).2.2,
     Nat.zero_le _ |>.trans_lt (qw c h).1, (qw c h).2.2⟩) low
  refine ⟨30*t,c,P c,Q c,by omega,by omega,hp,hq,Or.inl ?_⟩
  rw [← hx]
  exact ⟨(mem c hc).1,(w c hc).2.1,(w c hc).1,rfl⟩

end OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R2_H2_R3

