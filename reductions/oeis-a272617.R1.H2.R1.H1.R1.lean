import OMAReductions.R_oeis_a272617_R1_H2_R1

/-!
A new whole-width compositeness family: if the decimal width is a multiple
of 404, the concatenation is divisible by 101.

The concatenation and fixed-width boundary identities are from
ConcatPalindromeModEleven, the earlier reduction by @BulletproofXXII.
Here the two residues are tracked jointly modulo 101, in blocks of four
decimal widths. Source: OEIS A272617.
Credit: @kimihiro64
-/

namespace OMA.R_oeis_a272617_R1_H2_R1_H1_R1

open OMA.S_oeis_a272617

private abbrev K := ZMod 101
private abbrev W (n : ℕ) := (Nat.digits 10 n).length
private abbrev L (n : ℕ) := (((List.range n).map (· + 1)).map W).sum
private abbrev A (n : ℕ) : K := (a n : K)
private abbrev B (n : ℕ) : K := (10 : K) ^ (2 * L n)
private abbrev R (d : ℕ) : K := (10 : K)^d
private abbrev E (d : ℕ) : ℕ := 10^d-1

private theorem len_succ (n : ℕ) : L (n+1)=L n+W (n+1) := by
  simp [L,List.range_succ,List.map_append,List.sum_append]

private theorem stepA {t d : ℕ} (h : W (t+1)=d) :
    A (t+1)=R d*A t+(1+R d*B t)*((t+1 : ℕ) : K) := by
  have hh := ConcatPalindromeModEleven.value_succ t
  rw [ConcatPalindromeModEleven.sum_block] at hh
  change a (t+1)=(t+1)*10^(2*L t+W (t+1))+a t*10^W (t+1)+(t+1) at hh
  rw [h,pow_add] at hh
  change (a (t+1):K)=_
  rw [hh]
  push_cast
  ring

private theorem stepB {t d : ℕ} (h : W (t+1)=d) :
    B (t+1)=R d^2*B t := by
  change (10:K)^(2*L (t+1))=_
  rw [len_succ,h,Nat.mul_add,pow_add]
  change B t * (10:K)^(2*d) = ((10:K)^d)^2 * B t
  rw [← pow_mul, Nat.mul_comm d 2, mul_comm]

private theorem oneStep {t d : ℕ} (hr : R d=1)
    (h : ∀ i, t < i → i ≤ t+1 → W i=d) (hb : B t= -1) :
    A (t+1)=A t+0 ∧ B (t+1)= -1 := by
  have he := h (t+1) (by omega) le_rfl
  rw [stepA he,stepB he,hr,hb]
  norm_num

private theorem twoStep {t d : ℕ} (hr : R d= -1)
    (h : ∀ i, t < i → i ≤ t+2 → W i=d) (hb : B t= -1) :
    A (t+2)=A t+2 ∧ B (t+2)= -1 := by
  have h1 := h (t+1) (by omega) (by omega)
  have h2 : W ((t+1)+1)=d := h _ (by omega) (by omega)
  rw [show t+2=(t+1)+1 by omega,stepA h2,stepB h2,stepA h1,stepB h1,hr,hb]
  push_cast
  constructor <;> ring

private theorem oddPair {t d : ℕ} (hr : R d^2= -1)
    (h : ∀ i, t < i → i ≤ t+2 → W i=d) :
    A (t+2)= -A t+(1+R d)*(1-B t)*((t+1 : ℕ):K)+1-R d*B t ∧ B (t+2)=B t := by
  have h1 := h (t+1) (by omega) (by omega)
  have h2 : W ((t+1)+1)=d := h _ (by omega) (by omega)
  rw [show t+2=(t+1)+1 by omega,stepA h2,stepB h2,stepA h1,stepB h1]
  constructor
  · have ht : (((t+1)+1 : ℕ):K)=((t+1 : ℕ):K)+1 := by push_cast; ring
    rw [ht]
    linear_combination
      (A t+B t*((t+1 : ℕ):K)+R d*B t*((t+1 : ℕ):K)+R d*B t)*hr
  · rw [hr]
    ring

private theorem fourStep {t d : ℕ} (hr : R d^2= -1)
    (h : ∀ i, t < i → i ≤ t+4 → W i=d) (hb : B t= -1) :
    A (t+4)=A t+4*(1+R d) ∧ B (t+4)= -1 := by
  have e1 := oddPair (t:=t) hr (fun i hi hj => h i hi (by omega))
  have e2 := oddPair (t:=t+2) hr (fun i hi hj => h i (by omega) (by omega))
  rw [show t+4=t+2+2 by omega,e2.1,e2.2,e1.1,e1.2,hb]
  push_cast
  constructor <;> ring

private theorem repeat_block {s d m k : ℕ} {δ : K}
    (hr : ∀ t, (∀ i, t < i → i ≤ t+s → W i=d) → B t= -1 →
      A (t+s)=A t+δ ∧ B (t+s)= -1)
    (same : ∀ i, m < i → i ≤ m+s*k → W i=d) (hb : B m= -1) :
    A (m+s*k)=A m+(k:K)*δ ∧ B (m+s*k)= -1 := by
  induction k with
  | zero => simpa using hb
  | succ k ih =>
    have he : m+s*(k+1)=(m+s*k)+s := by ring
    have old := ih (fun i hi hj => same i hi (by rw [he]; omega))
    have now := hr (m+s*k) (fun i hi hj => same i (by omega) (by rw [he]; exact hj)) old.2
    rw [he,now.1,now.2,old.1]
    push_cast
    constructor <;> ring

private theorem end_step (d : ℕ) : E d+9*10^d=E (d+1) := by
  change 10^d-1+9*10^d=10^(d+1)-1
  rw [pow_succ]
  have hp : 0 < 10^d := by positivity
  omega

private theorem end_width {i d : ℕ} (lo : E d < i) (hi : i ≤ E (d+1)) :
    W i=d+1 := by
  apply ConcatPalindromeModEleven.width_eq (d:=d+1) (by omega) _ hi
  change E ((d+1)-1) < i
  simpa only [Nat.add_sub_cancel] using lo

private theorem radix_mod (d : ℕ) : R d=R (d%4) := by
  calc
    R d = R (4*(d/4)+d%4) := congrArg R (by omega)
    _ = R (d%4) := by
      change (10:K)^(4*(d/4)+d%4)=(10:K)^(d%4)
      rw [pow_add,pow_mul,show (10:K)^4=1 by decide,one_pow,one_mul]

private theorem even_radix_two {d : ℕ} (h : d%4=2) : R d= -1 := by
  rw [radix_mod,h]
  decide

private theorem odd_radix_sq {d : ℕ} (h : d%4=1 ∨ d%4=3) : R d^2= -1 := by
  rw [radix_mod]
  rcases h with h|h <;> rw [h] <;> decide

private theorem zero_radix {d : ℕ} (h : d%4=0) : R d=1 := by
  rw [radix_mod,h]
  simp

private theorem complete_block (d : ℕ) (hd : 1≤d) (hb : B (E d)= -1) :
    A (E (d+1))=A (E d)+
      (9*10^d:ℕ)*(if (d+1)%4=0 then 0 else if (d+1)%4=2 then 1 else 1+R (d+1)) ∧
    B (E (d+1))= -1 := by
  have hw : ∀ i, E d < i → i ≤ E d+9*10^d → W i=d+1 := by
    intro i h1 h2
    exact end_width h1 (by simpa only [end_step] using h2)
  by_cases h0 : (d+1)%4=0
  · have h := repeat_block (m:=E d) (k:=9*10^d) (s:=1) (δ:=0)
      (fun t h hb' => oneStep (zero_radix h0) h hb') (by simpa using hw) hb
    simpa only [one_mul,end_step,if_pos h0] using h
  by_cases h2 : (d+1)%4=2
  · obtain ⟨k,hk⟩ : 2 ∣ 9*10^d := by
      exact dvd_mul_of_dvd_right (dvd_trans (by decide : 2∣10) (dvd_pow_self _ (by omega : d≠0))) _
    have h := repeat_block (m:=E d) (k:=k) (s:=2) (δ:=2)
      (fun t h hb' => twoStep (even_radix_two h2) h hb') (by simpa only [hk] using hw) hb
    rw [←end_step,hk,if_neg h0,if_pos h2]
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_one,mul_comm (2:K)] using h
  · have hd2 : 2≤d := by omega
    obtain ⟨k,hk⟩ : 4 ∣ 9*10^d := by
      exact dvd_mul_of_dvd_right
        (dvd_trans (by decide : 4∣(10:ℕ)^2) (pow_dvd_pow 10 hd2)) _
    have ho : (d+1)%4=1 ∨ (d+1)%4=3 := by omega
    have h := repeat_block (m:=E d) (k:=k) (s:=4) (δ:=4*(1+R (d+1)))
      (fun t h hb' => fourStep (odd_radix_sq ho) h hb') (by simpa only [hk] using hw) hb
    rw [←end_step,hk,if_neg h0,if_neg h2]
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_comm (4:K) (k:K),mul_assoc] using h

private theorem base_B : B (E 1)= -1 := by decide

private theorem base_A : A (E 1)=99 := by decide

private theorem endpoint_B (d : ℕ) (hd : 1≤d) : B (E d)= -1 := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h : d=0
    · subst d; exact base_B
    · exact (complete_block d (by omega) (ih (by omega))).2

private theorem width_delta (d : ℕ) (hd : 1≤d) :
    A (E (d+1))=A (E d)+
      (if d%4=0 then 99 else if d%4=1 then 90 else if d%4=2 then 81 else 0) := by
  have h := (complete_block d hd (endpoint_B d hd)).1
  rw [h]
  have hr := radix_mod d
  have hs := radix_mod (d+1)
  have hu : d%4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases i : d%4
  all_goals
    have j : (d+1)%4 = ((d%4)+1)%4 := by omega
    rw [j,i] at hs ⊢
    change (10:K)^d = R _ at hr
    push_cast
    rw [hr]
    try rw [hs]
    congr 1

private theorem base_four : A (E 4)=68 := by
  have h1 := width_delta 1 (by decide)
  have h2 := width_delta 2 (by decide)
  have h3 := width_delta 3 (by decide)
  change A (E 2) = A (E 1) + 90 at h1
  change A (E 3) = A (E 2) + 81 at h2
  change A (E 4) = A (E 3) + 0 at h3
  rw [h3,h2,h1,base_A]
  decide

private theorem every_four (k : ℕ) (hk : 0 < k) :
    A (E (4*k))=68*(k:K) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hz : k=0
    · subst k
      exact base_four
    have h0 := width_delta (4*k) (by omega)
    have h1 := width_delta (4*k+1) (by omega)
    have h2 := width_delta (4*k+2) (by omega)
    have h3 := width_delta (4*k+3) (by omega)
    rw [show (4*k)%4=0 by omega] at h0
    rw [show (4*k+1)%4=1 by omega] at h1
    rw [show (4*k+2)%4=2 by omega] at h2
    rw [show (4*k+3)%4=3 by omega] at h3
    norm_num at h0 h1 h2 h3
    rw [show 4*(k+1)=4*k+3+1 by omega,h3,h2,h1,h0,ih (by omega)]
    push_cast
    have ht : (99+90+81:K)=68 := by decide
    linear_combination ht

theorem width_multiple_composite {n : ℕ} (hn : 1000 ≤ n)
    (hw : 404 ∣ W n) : ¬ (a n).Prime := by
  intro hp
  obtain ⟨d, dlo, dhi⟩ := ConcatPalindromeModEleven.width_bounds (show 0 < n by omega)
  change 0 < W n at d
  change E (W n-1) < n at dlo
  change n ≤ E (W n) at dhi
  obtain ⟨k,hk⟩ := hw
  have hkpos : 0 < k := by omega
  let w := W n-1
  change E w < n at dlo
  have he : w+1=W n := by dsimp [w]; omega
  have hr : R (W n)=1 := zero_radix (by omega)
  have hBw : B (E w)= -1 := endpoint_B w (by dsimp [w]; omega)
  have same : ∀ i, E w < i → i ≤ E (W n) → W i=W n := by
    intro i h1 h2
    exact ConcatPalindromeModEleven.width_eq d h1 h2
  have hnA := repeat_block (m:=E w) (k:=n-E w) (s:=1) (δ:=0)
    (fun t h hb => oneStep hr h hb) (by intro i hi hj; simp only [one_mul] at hj; exact same i hi (by omega)) hBw
  have heA := repeat_block (m:=E w) (k:=E (W n)-E w) (s:=1) (δ:=0)
    (fun t h hb => oneStep hr h hb) (by intro i hi hj; simp only [one_mul] at hj; exact same i hi (by omega)) hBw
  rw [one_mul,show E w+(n-E w)=n by omega,mul_zero,add_zero] at hnA
  rw [one_mul,show E w+(E (W n)-E w)=E (W n) by omega,mul_zero,add_zero] at heA
  have hz : A n=0 := by
    rw [hnA.1,← heA.1,hk,show 404*k=4*(101*k) by ring,every_four _ (by omega)]
    push_cast
    have zz : (101:K)=0 := by decide
    rw [zz,zero_mul,mul_zero]
  have hdvd := (ZMod.natCast_eq_zero_iff (a n) 101).mp hz
  obtain ⟨t,ht⟩ : ∃ t, n=t+1 := ⟨n-1,by omega⟩
  obtain ⟨X,d,hX,hd,hterm⟩ := OMA.R_oeis_a272617_R1.a_succ t
  rw [←ht] at hterm
  have hm : n ≤ a n := by omega
  have hl : 101 < a n := by omega
  rcases hp.eq_one_or_self_of_dvd 101 hdvd with h|h <;> omega

/-- Widths divisible by four, excluding the new modulo-101 family. -/
def H1 : Prop := ∀ n : ℕ, 1000 ≤ n → n%6=1 → n%5≠0 →
  Even (Nat.digits 10 n).length →
  (n : ZMod 11)*(n+1)≠((Nat.digits 10 n).length:ZMod 11) →
  4 ∣ (Nat.digits 10 n).length → ¬404 ∣ (Nat.digits 10 n).length → ¬(a n).Prime

/-- Other even widths surviving the previous modulo-eleven test. -/
def H2 : Prop := ∀ n : ℕ, 1000 ≤ n → n%6=1 → n%5≠0 →
  Even (Nat.digits 10 n).length →
  (n : ZMod 11)*(n+1)≠((Nat.digits 10 n).length:ZMod 11) →
  ¬4 ∣ (Nat.digits 10 n).length → ¬(a n).Prime

theorem main : H1 → H2 → OMA.R_oeis_a272617_R1_H2_R1.H1 := by
  intro h1 h2 n hn h6 h5 hev h11
  by_cases h404 : 404 ∣ W n
  · exact width_multiple_composite hn h404
  by_cases h4 : 4 ∣ W n
  · exact h1 n hn h6 h5 hev h11 h4 h404
  · exact h2 n hn h6 h5 hev h11 h4

end OMA.R_oeis_a272617_R1_H2_R1_H1_R1

