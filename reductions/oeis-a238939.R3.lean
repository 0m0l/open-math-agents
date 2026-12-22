import OMAStatements.S_oeis_a238939

/-!
# Exact decimal suffix census and a uniform power saving for zeroless powers of three

For every t ≥ 0, the powers of 3 run through a cycle of length 500·10^t
modulo 10^(t+4). Precisely 324·9^t positions have no zero among those t+4
padded decimal places. The resulting proportion is (81/125)(9/10)^t.

The number of entirely zeroless powers among 3^start,...,3^(start+N−1)
is bounded uniformly in the start by a constant times N^(log_10 9).
Consequently their exponent set has zero upper Banach density. The period
comes from the two-adic and five-adic lifting-the-exponent formulas. Every
extension of an orbit residue modulo 10000 by t arbitrary decimal digits
occurs during the longer period, which gives the exact census.

The 23 registered exponents through 68 are checked. The two residual
hypotheses concern only exponents whose first floor(log_10 k)+4 digits
from the right all survive. They require a zero somewhere in the remaining
higher digits of a power of 9 or of three times a power of 9.

Source: https://oeis.org/A238939 . Registration by @keiichisince1986-bot.
Prior reductions by @loopstudioapp and @willperacchio treated fixed suffix
conditions and finite exponents. The present growing suffix census applies
at every width.
-/

namespace OMA.R_oeis_a238939_R3

/-- Three has period four modulo five. -/
theorem exponent_four (d : ℕ) (h : 1 ≡ 3^d [MOD 5]) : 4 ∣ d := by
  have he : 3^d ≡ 3^(d%4) [MOD 5] := by
    conv_lhs => rw [← Nat.mod_add_div d 4, pow_add, pow_mul]
    simpa using (Nat.ModEq.refl (3^(d%4)) (n:=5)).mul ((by decide : 3^4 ≡ 1 [MOD 5]).pow (d/4))
  have hc := h.trans he
  have hm := Nat.mod_lt d (by decide : 0<4)
  apply Nat.dvd_of_mod_eq_zero
  by_contra hn
  have hor : d%4=1 ∨ d%4=2 ∨ d%4=3 := by omega
  rcases hor with h1|h2|h3
  · rw [h1] at hc; exact (by decide : ¬(1 ≡ 3^1 [MOD 5])) hc
  · rw [h2] at hc; exact (by decide : ¬(1 ≡ 3^2 [MOD 5])) hc
  · rw [h3] at hc; exact (by decide : ¬(1 ≡ 3^3 [MOD 5])) hc

/-- Full decimal return-time criterion, simultaneously at the primes two and five. -/
theorem return_criterion (t d : ℕ) :
    1 ≡ 3^d [MOD 10^(t+4)] ↔ 500*10^t ∣ d := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  by_cases h0 : d=0
  · simp [h0, Nat.ModEq]
  by_cases hf : 4 ∣ d
  · obtain ⟨e,rfl⟩ := hf
    have hn : e ≠ 0 := by omega
    have hs : 3^(4*e)-1 ≠ 0 := by
      have := Nat.one_lt_pow h0 (by decide : 1<3); omega
    have hle := Nat.one_le_pow (4*e) 3 (by decide)
    rw [Nat.modEq_iff_dvd' hle]
    have eqp : 3^(4*e)=81^e := by rw [pow_mul]; norm_num
    have l2 := padicValNat.pow_two_sub_one (by decide : 1<3) (by decide) h0 (show Even (4*e) from ⟨2*e,by omega⟩)
    rw [padicValNat.mul (by decide : 4≠0) hn] at l2
    have l5 := padicValNat.pow_sub_pow (p:=5) (by decide : Odd 5) (by decide : 1<81) (by decide) (by decide) hn
    norm_num at l2 l5
    have calcVal (p n j : ℕ) [Fact p.Prime] (hnn : n≠0) (lo : p^j∣n) (hi : ¬p^(j+1)∣n) :
        padicValNat p n=j := by
      have := (padicValNat_dvd_iff_le hnn).mp lo
      have := mt (padicValNat_dvd_iff_le hnn).mpr hi
      omega
    have c2 := calcVal 2 4 2 (by decide) (by decide) (by decide)
    have c5 := calcVal 5 80 1 (by decide) (by decide) (by decide)
    rw [←eqp] at l5
    have split (i j n : ℕ) : 2^i*5^j∣n ↔ 2^i∣n ∧ 5^j∣n :=
      ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,
        fun ⟨a,b⟩ => (((by decide : Nat.Coprime 2 5).pow_left i).pow_right j).mul_dvd_of_dvd_of_dvd a b⟩
    have m1 : (10:ℕ)^(t+4)=2^(t+4)*5^(t+4) := by rw [←mul_pow]; norm_num
    have m2 : 500*10^t=4*(2^t*5^(t+3)) := by rw [pow_add,show (10:ℕ)=2*5 by decide,mul_pow]; ring
    rw [m1, m2, Nat.mul_dvd_mul_iff_left (by decide : 0<4), split, split,
      padicValNat_dvd_iff_le hs, padicValNat_dvd_iff_le hs,
      padicValNat_dvd_iff_le hn, padicValNat_dvd_iff_le hn]
    omega
  · have ht : 5 ∣ 10^(t+4) := dvd_trans (by decide : 5∣10) (dvd_pow_self _ (by omega))
    have h500 : 4 ∣ 500*10^t := dvd_mul_of_dvd_left (by decide) _
    exact ⟨fun h => (hf (exponent_four d (h.of_dvd ht))).elim,fun h => (hf (h500.trans h)).elim⟩

/-- Equality of decimal suffixes of two powers is exactly congruence modulo the period. -/
theorem exponent_congruence (t a b : ℕ) :
    3^a ≡ 3^b [MOD 10^(t+4)] ↔ a ≡ b [MOD 500*10^t] := by
  have ordered (u d : ℕ) : 3^u ≡ 3^(u+d) [MOD 10^(t+4)] ↔ u ≡ u+d [MOD 500*10^t] := by
    have cop : Nat.Coprime (10^(t+4)) (3^u) := ((by decide : Nat.Coprime 10 3).pow_left _).pow_right _
    rw [Nat.modEq_iff_dvd' (by omega : u ≤ u+d),Nat.add_sub_cancel_left,←return_criterion]
    constructor
    · intro hd
      exact Nat.ModEq.cancel_left_of_coprime cop (by simpa [pow_add] using hd)
    · intro hd
      simpa [pow_add] using hd.mul_left (3^u)
  rcases le_total a b with hab | hba
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hab; exact ordered _ _
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hba
    exact ⟨fun h => ((ordered b d).mp h.symm).symm,fun h => ((ordered b d).mpr h.symm).symm⟩

/-- Distinct positions within one full period have distinct suffixes. -/
theorem suffix_injective (t start : ℕ) :
    Set.InjOn (fun k : ℕ => 3^(start+k) % 10^(t+4)) (↑(Finset.range (500*10^t)) : Set ℕ) := by
  intro a ha b hb h
  exact (((exponent_congruence t _ _).mp h).add_left_cancel' start).eq_of_lt_of_lt
    (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)

end OMA.R_oeis_a238939_R3

namespace OMA.R_oeis_a238939_R3

/-- All decimal numbers represented by at most m nonzero decimal digits, including the empty word. -/
theorem empty_mem (m : ℕ) : 0 ∈ (Nat.rec (motive := fun _ => Finset ℕ) ({0} : Finset ℕ) (fun _ prev => insert 0 (((Finset.Icc 1 9) ×ˢ prev).image (fun p => p.1+10*p.2)))) m := by
  let suffixes : ℕ → Finset ℕ := Nat.rec (motive := fun _ => Finset ℕ) ({0} : Finset ℕ) (fun _ prev => insert 0 (((Finset.Icc 1 9) ×ˢ prev).image (fun p => p.1+10*p.2)))
  change 0 ∈ suffixes m
  cases m <;> simp [suffixes]

theorem suffixes_card (m : ℕ) : 8*((Nat.rec (motive := fun _ => Finset ℕ) ({0} : Finset ℕ) (fun _ prev => insert 0 (((Finset.Icc 1 9) ×ˢ prev).image (fun p => p.1+10*p.2)))) m).card+1 ≤ 9^(m+1) := by
  let suffixes : ℕ → Finset ℕ := Nat.rec (motive := fun _ => Finset ℕ) ({0} : Finset ℕ) (fun _ prev => insert 0 (((Finset.Icc 1 9) ×ˢ prev).image (fun p => p.1+10*p.2)))
  change 8*(suffixes m).card+1 ≤ 9^(m+1)
  induction m with
  | zero => decide
  | succ m ih =>
    have hc := Finset.card_insert_le 0 (((Finset.Icc 1 9) ×ˢ suffixes m).image (fun p => p.1+10*p.2))
    have hi := Finset.card_image_le (s:=(Finset.Icc 1 9) ×ˢ suffixes m) (f:=fun p => p.1+10*p.2)
    simp only [Finset.card_product] at hi
    have nine : (Finset.Icc 1 9 : Finset ℕ).card = 9 := by decide
    rw [nine] at hi
    change 8*(insert 0 (((Finset.Icc 1 9) ×ˢ suffixes m).image (fun p => p.1+10*p.2))).card+1 ≤ _
    rw [pow_succ (9:ℕ) (m+1)]
    omega

theorem suffixes_contain_words (m : ℕ) (L : List ℕ) (hl : L.length ≤ m)
    (hd : ∀ d ∈ L, 1 ≤ d ∧ d ≤ 9) : Nat.ofDigits 10 L ∈ (Nat.rec (motive := fun _ => Finset ℕ) ({0} : Finset ℕ) (fun _ prev => insert 0 (((Finset.Icc 1 9) ×ˢ prev).image (fun p => p.1+10*p.2)))) m := by
  let suffixes : ℕ → Finset ℕ := Nat.rec (motive := fun _ => Finset ℕ) ({0} : Finset ℕ) (fun _ prev => insert 0 (((Finset.Icc 1 9) ×ˢ prev).image (fun p => p.1+10*p.2)))
  change Nat.ofDigits 10 L ∈ suffixes m
  induction m generalizing L with
  | zero =>
    have : L=[] := List.length_eq_zero_iff.mp (by omega)
    simp [this, suffixes]
  | succ m ih =>
    cases L with
    | nil => exact empty_mem (m+1)
    | cons a l =>
      have ha := hd a (by simp)
      have ht : Nat.ofDigits 10 l ∈ suffixes m :=
        ih l (by simpa using hl) (fun d h => hd d (List.mem_cons_of_mem _ h))
      apply Finset.mem_insert_of_mem
      apply Finset.mem_image.mpr
      exact ⟨(a,Nat.ofDigits 10 l),Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ha,ht⟩,by simp [Nat.ofDigits_cons]⟩

theorem suffixes_contain_remainders (m n : ℕ) (hz : 0 ∉ Nat.digits 10 n) :
    n % 10^m ∈ (Nat.rec (motive := fun _ => Finset ℕ) ({0} : Finset ℕ) (fun _ prev => insert 0 (((Finset.Icc 1 9) ×ˢ prev).image (fun p => p.1+10*p.2)))) m := by
  let suffixes : ℕ → Finset ℕ := Nat.rec (motive := fun _ => Finset ℕ) ({0} : Finset ℕ) (fun _ prev => insert 0 (((Finset.Icc 1 9) ×ˢ prev).image (fun p => p.1+10*p.2)))
  change n % 10^m ∈ suffixes m
  rw [Nat.self_mod_pow_eq_ofDigits_take m n (by decide : 2 ≤ 10)]
  apply suffixes_contain_words
  · simp
  · intro d hd
    have hh := List.mem_of_mem_take hd
    have lt := Nat.digits_lt_base (by decide : 1<10) hh
    have hn : d ≠ 0 := fun e => hz (e ▸ hh)
    omega

end OMA.R_oeis_a238939_R3

namespace OMA.R_oeis_a238939_R3

/-- Check exactly m digits, padding a short number on the left with zeros. -/
theorem clean_join (a b r s : ℕ) (hr : r<10^a) :
    (Nat.rec (motive := fun _ => ℕ → Bool) (fun (_ : ℕ) => true) (fun _ prev (n : ℕ) => (n%10 != 0) && prev (n/10))) (a+b) (r+10^a*s)=((Nat.rec (motive := fun _ => ℕ → Bool) (fun (_ : ℕ) => true) (fun _ prev (n : ℕ) => (n%10 != 0) && prev (n/10))) a r && (Nat.rec (motive := fun _ => ℕ → Bool) (fun (_ : ℕ) => true) (fun _ prev (n : ℕ) => (n%10 != 0) && prev (n/10))) b s) := by
  let clean : ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → Bool) (fun (_ : ℕ) => true) (fun _ prev (n : ℕ) => (n%10 != 0) && prev (n/10))
  change clean (a+b) (r+10^a*s)=(clean a r && clean b s)
  induction a generalizing r with
  | zero =>
    have rr : r=0 := by simpa using hr
    simp [rr,clean]
  | succ a ih =>
    have eq : r+10^(a+1)*s = r+(10^a*s)*10 := by rw [pow_succ]; ring
    have hh : r/10 < 10^a := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using hr)
    simp [Nat.succ_add,clean,eq,Nat.add_mul_div_right,ih _ hh,Bool.and_assoc]

theorem clean_mod (m n : ℕ) : (Nat.rec (motive := fun _ => ℕ → Bool) (fun (_ : ℕ) => true) (fun _ prev (n : ℕ) => (n%10 != 0) && prev (n/10))) m (n%10^m)=(Nat.rec (motive := fun _ => ℕ → Bool) (fun (_ : ℕ) => true) (fun _ prev (n : ℕ) => (n%10 != 0) && prev (n/10))) m n := by
  let clean : ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → Bool) (fun (_ : ℕ) => true) (fun _ prev (n : ℕ) => (n%10 != 0) && prev (n/10))
  change clean m (n%10^m)=clean m n
  have h := clean_join m 0 (n%10^m) (n/10^m) (Nat.mod_lt _ (by positivity))
  simpa [Nat.mod_add_div,clean] using h.symm

theorem words_card (t : ℕ) : ((fun (t : ℕ) => (Finset.range (10^t)).filter fun k => (Nat.rec (motive := fun _ => ℕ → Bool) (fun (_ : ℕ) => true) (fun _ prev (n : ℕ) => (n%10 != 0) && prev (n/10))) t k = true) t).card=9^t := by
  let clean : ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → Bool) (fun (_ : ℕ) => true) (fun _ prev (n : ℕ) => (n%10 != 0) && prev (n/10))
  let fullWords : ℕ → Finset ℕ := fun (t : ℕ) => (Finset.range (10^t)).filter fun (k : ℕ) => (Nat.rec (motive := fun _ => ℕ → Bool) (fun (_ : ℕ) => true) (fun _ prev (n : ℕ) => (n%10 != 0) && prev (n/10))) t k = true
  change (fullWords t).card=9^t
  induction t with
  | zero => decide
  | succ t ih =>
    let A := (Finset.Icc 1 9 : Finset ℕ) ×ˢ fullWords t
    let f : ℕ × ℕ → ℕ := fun p => p.1+10*p.2
    have Aeq : fullWords (t+1)=A.image f := by
      ext n
      constructor
      · intro hn
        have hx := Finset.mem_filter.mp hn
        have hbound := Finset.mem_range.mp hx.1
        have hv := (Bool.and_eq_true_iff.mp hx.2)
        have hh : 0<n%10 := Nat.pos_of_ne_zero (by simpa using hv.1)
        have hd : n%10≤9 := by omega
        have hsmall : n/10<10^t := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using hbound)
        refine Finset.mem_image.mpr ⟨(n%10,n/10),Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hh,hd⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsmall,hv.2⟩⟩,Nat.mod_add_div _ _⟩
      · intro hn
        obtain ⟨⟨d,u⟩,h,rfl⟩ := Finset.mem_image.mp hn
        obtain ⟨hd,hu⟩ := Finset.mem_product.mp h
        have hh := Finset.mem_Icc.mp hd
        have hb := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
        have hw := (Finset.mem_filter.mp hu).2
        apply Finset.mem_filter.mpr
        dsimp [f]
        constructor
        · apply Finset.mem_range.mpr
          rw [pow_succ]
          omega
        · simp only [Bool.and_eq_true_iff, bne_iff_ne]
          have c1 : (d+10*u)%10=d := by omega
          have c2 : (d+10*u)/10=u := by omega
          exact ⟨by rw [c1]; omega,by rwa [c2]⟩
    have inj : Set.InjOn f (↑A : Set (ℕ × ℕ)) := by
      rintro ⟨a,b⟩ ha ⟨c,d⟩ hc h
      have h1 := Finset.mem_Icc.mp (Finset.mem_product.mp ha).1
      have h2 := Finset.mem_Icc.mp (Finset.mem_product.mp hc).1
      dsimp [f] at h
      apply Prod.ext <;> dsimp <;> omega
    rw [Aeq,Finset.card_image_of_injOn inj,Finset.card_product,ih,pow_succ]
    have : (Finset.Icc 1 9 : Finset ℕ).card=9 := by decide
    rw [this,mul_comm]

theorem residue_eq (k : ℕ) : (fun (k : ℕ) => (3^(k%25) * (3^25%10000)^(k/25))%10000) k=3^k%10000 := by
  let residue : ℕ → ℕ := fun (k : ℕ) => (3^(k%25) * (3^25%10000)^(k/25))%10000
  change residue k=3^k%10000
  dsimp only [residue]
  have hh := (Nat.mod_modEq (3^25) 10000).pow (k/25)
  have h2 := hh.mul_left (3^(k%25))
  rw [←pow_mul,←pow_add,Nat.mod_add_div] at h2
  exact h2

set_option maxRecDepth 4096 in
theorem base_census :
    ((Finset.range 500).filter fun k => (Nat.rec (motive := fun _ => ℕ → Bool) (fun (_ : ℕ) => true) (fun _ prev (n : ℕ) => (n%10 != 0) && prev (n/10))) 4 (3^k%10000)).card=324 := by
  let clean : ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → Bool) (fun (_ : ℕ) => true) (fun _ prev (n : ℕ) => (n%10 != 0) && prev (n/10))
  change ((Finset.range 500).filter fun (k : ℕ) => (Nat.rec (motive := fun _ => ℕ → Bool) (fun (_ : ℕ) => true) (fun _ prev (n : ℕ) => (n%10 != 0) && prev (n/10))) 4 (3^k%10000) = true).card=324
  calc
    _ = ((Finset.range 500).filter (fun (k : ℕ) => (Nat.rec (motive := fun _ => ℕ → Bool) (fun (_ : ℕ) => true) (fun _ prev (n : ℕ) => (n%10 != 0) && prev (n/10))) 4 ((3^(k%25) * (3^25%10000)^(k/25))%10000) = true)).card := by
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro k _
      rw [← residue_eq k]
    _ = 324 := by decide

end OMA.R_oeis_a238939_R3

namespace OMA.R_oeis_a238939_R3

theorem orbit_card (t : ℕ) : ((fun (t : ℕ) => (Finset.range (500*10^t)).image fun k => 3^k % 10^(t+4)) t).card=500*10^t := by
  let orbit : ℕ → Finset ℕ := fun (t : ℕ) => (Finset.range (500*10^t)).image fun k => 3^k % 10^(t+4)
  change (orbit t).card=500*10^t
  dsimp only [orbit]
  rw [Finset.card_image_of_injOn,Finset.card_range]
  simpa only [zero_add] using suffix_injective t 0

theorem orbit_zero_lt {r : ℕ} (hr : r ∈ (fun (t : ℕ) => (Finset.range (500*10^t)).image fun k => 3^k % 10^(t+4)) 0) : r < 10000 := by
  let orbit : ℕ → Finset ℕ := fun (t : ℕ) => (Finset.range (500*10^t)).image fun k => 3^k % 10^(t+4)
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hr
  exact Nat.mod_lt _ (by decide)

/-- Choose a four-place suffix and the block written immediately to its left. -/
theorem blocks_mem (A B : Finset ℕ) {u v : ℕ} (hu : u∈A) (hv : v∈B) :
    u+10000*v ∈ (fun (A B : Finset ℕ) => (A ×ˢ B).image fun p => p.1+10000*p.2) A B := by
  let blocks : Finset ℕ → Finset ℕ → Finset ℕ := fun (A B : Finset ℕ) => (A ×ˢ B).image fun p => p.1+10000*p.2
  change u+10000*v ∈ blocks A B
  exact Finset.mem_image.mpr ⟨(u,v),Finset.mem_product.mpr ⟨hu,hv⟩,rfl⟩

theorem blocks_injective (A B : Finset ℕ) (hA : ∀ a ∈ A, a<10000) :
    Set.InjOn (fun p : ℕ × ℕ => p.1+10000*p.2) (↑(A ×ˢ B) : Set (ℕ × ℕ)) := by
  rintro ⟨a,b⟩ ha ⟨c,d⟩ hc h
  have h1 := hA _ (Finset.mem_product.mp ha).1
  have h2 := hA _ (Finset.mem_product.mp hc).1
  dsimp at h
  apply Prod.ext <;> dsimp <;> omega

theorem blocks_card (A B : Finset ℕ) (hA : ∀ a ∈ A, a<10000) :
    ((fun (A B : Finset ℕ) => (A ×ˢ B).image fun p => p.1+10000*p.2) A B).card=A.card*B.card := by
  let blocks : Finset ℕ → Finset ℕ → Finset ℕ := fun (A B : Finset ℕ) => (A ×ˢ B).image fun p => p.1+10000*p.2
  change (blocks A B).card=A.card*B.card
  dsimp only [blocks]
  rw [Finset.card_image_of_injOn (blocks_injective A B hA),Finset.card_product]

/-- Every extension of any attainable last four digits by t arbitrary digits occurs exactly once. -/
theorem orbit_extension (t : ℕ) : (fun (t : ℕ) => (Finset.range (500*10^t)).image fun k => 3^k % 10^(t+4)) t = (fun (A B : Finset ℕ) => (A ×ˢ B).image fun p => p.1+10000*p.2) ((fun (t : ℕ) => (Finset.range (500*10^t)).image fun k => 3^k % 10^(t+4)) 0) (Finset.range (10^t)) := by
  let orbit : ℕ → Finset ℕ := fun (t : ℕ) => (Finset.range (500*10^t)).image fun k => 3^k % 10^(t+4)
  let blocks : Finset ℕ → Finset ℕ → Finset ℕ := fun (A B : Finset ℕ) => (A ×ˢ B).image fun p => p.1+10000*p.2
  change orbit t = blocks (orbit 0) (Finset.range (10^t))
  suffices general : ∀ A : Finset ℕ, A=orbit 0 → orbit t=blocks A (Finset.range (10^t)) from general _ rfl
  intro A hA
  apply Finset.eq_of_subset_of_card_le
  · intro n hn
    dsimp only [orbit] at hn
    have hex : ∃ k ∈ Finset.range (500*10^t), 3^k % 10^(t+4)=n := Finset.mem_image.mp hn
    let k := hex.choose
    have hk : 3^k % 10^(t+4)=n := hex.choose_spec.2
    let r := 3^k % 10^(t+4)
    have hr : r < 10000*10^t := by
      have hh := Nat.mod_lt (3^k) (show 0 < 10^(t+4) by positivity)
      simpa [r,pow_add,mul_comm] using hh
    have h4 : 10000 ∣ 10^(t+4) := by rw [pow_add]; exact dvd_mul_left _ _
    have hre : r%10000=3^k%10000 := Nat.mod_mod_of_dvd _ h4
    have small : 3^(k%500) ≡ 3^k [MOD 10000] :=
      (exponent_congruence 0 _ _).mpr (by simp [Nat.ModEq])
    have hbase : r%10000 ∈ orbit 0 :=
      Finset.mem_image.mpr ⟨k%500,Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),by simpa [hre,Nat.ModEq] using small⟩
    have hhigh : r/10000 < 10^t := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [mul_comm] using hr)
    have hbaseA : r%10000 ∈ A := hA.symm ▸ hbase
    have hparts := blocks_mem A (Finset.range (10^t)) (u:=r%10000) (v:=r/10000) hbaseA (Finset.mem_range.mpr hhigh)
    have hsum : r%10000+10000*(r/10000)=n := (Nat.mod_add_div _ _).trans hk
    exact hsum ▸ hparts
  · rw [hA,orbit_card, blocks_card _ _ (fun _ => orbit_zero_lt),orbit_card,Finset.card_range]
    simp

end OMA.R_oeis_a238939_R3

namespace OMA.R_oeis_a238939_R3

theorem block_filter (t : ℕ) (A : Finset ℕ) (ha : ∀ a∈A, a<10000) :
    ((fun (A B : Finset ℕ) => (A ×ˢ B).image fun p => p.1+10000*p.2) A (Finset.range (10^t))).filter (fun x => (Nat.rec (motive := fun _ => ℕ → Bool) (fun (_ : ℕ) => true) (fun _ prev (n : ℕ) => (n%10 != 0) && prev (n/10))) (t+4) x) =
      (fun (A B : Finset ℕ) => (A ×ˢ B).image fun p => p.1+10000*p.2) (A.filter fun x => (Nat.rec (motive := fun _ => ℕ → Bool) (fun (_ : ℕ) => true) (fun _ prev (n : ℕ) => (n%10 != 0) && prev (n/10))) 4 x) ((fun (t : ℕ) => (Finset.range (10^t)).filter fun k => (Nat.rec (motive := fun _ => ℕ → Bool) (fun (_ : ℕ) => true) (fun _ prev (n : ℕ) => (n%10 != 0) && prev (n/10))) t k = true) t) := by
  let clean : ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → Bool) (fun (_ : ℕ) => true) (fun _ prev (n : ℕ) => (n%10 != 0) && prev (n/10))
  let fullWords : ℕ → Finset ℕ := fun (t : ℕ) => (Finset.range (10^t)).filter fun (k : ℕ) => (Nat.rec (motive := fun _ => ℕ → Bool) (fun (_ : ℕ) => true) (fun _ prev (n : ℕ) => (n%10 != 0) && prev (n/10))) t k = true
  let blocks : Finset ℕ → Finset ℕ → Finset ℕ := fun (A B : Finset ℕ) => (A ×ˢ B).image fun p => p.1+10000*p.2
  change (blocks A (Finset.range (10^t))).filter (fun (x : ℕ) => (Nat.rec (motive := fun _ => ℕ → Bool) (fun (_ : ℕ) => true) (fun _ prev (n : ℕ) => (n%10 != 0) && prev (n/10))) (t+4) x = true) =
          blocks (A.filter fun (x : ℕ) => (Nat.rec (motive := fun _ => ℕ → Bool) (fun (_ : ℕ) => true) (fun _ prev (n : ℕ) => (n%10 != 0) && prev (n/10))) 4 x = true) (fullWords t)
  dsimp only [blocks]
  rw [Finset.filter_image]
  apply congrArg (Finset.image (fun p : ℕ × ℕ => p.1+10000*p.2))
  ext ⟨r,b⟩
  simp only [Finset.mem_filter,Finset.mem_product,fullWords]
  constructor
  · rintro ⟨⟨hr,hb⟩,h⟩
    have hg := clean_join 4 t r b (ha _ hr)
    rw [Nat.add_comm 4 t] at hg
    have hc : clean 4 r = true ∧ clean t b = true := Bool.and_eq_true_iff.mp (hg ▸ h)
    exact ⟨⟨hr,hc.1⟩,⟨hb,hc.2⟩⟩
  · rintro ⟨⟨hr,h1⟩,⟨hb,h2⟩⟩
    refine ⟨⟨hr,hb⟩,?_⟩
    have hg := clean_join 4 t r b (ha _ hr)
    rw [Nat.add_comm 4 t] at hg
    simpa [h1,h2] using hg

/-- Number of powers in one complete period with a nonzero digit in every tested position. -/
theorem periodic_census (t : ℕ) :
   ((Finset.range (500*10^t)).filter fun k => (Nat.rec (motive := fun _ => ℕ → Bool) (fun (_ : ℕ) => true) (fun _ prev (n : ℕ) => (n%10 != 0) && prev (n/10))) (t+4) (3^k%10^(t+4))).card = 324*9^t := by
  let clean : ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → Bool) (fun (_ : ℕ) => true) (fun _ prev (n : ℕ) => (n%10 != 0) && prev (n/10))
  let orbit : ℕ → Finset ℕ := fun (t : ℕ) => (Finset.range (500*10^t)).image fun k => 3^k % 10^(t+4)
  change ((Finset.range (500*10^t)).filter fun (k : ℕ) => (Nat.rec (motive := fun _ => ℕ → Bool) (fun (_ : ℕ) => true) (fun _ prev (n : ℕ) => (n%10 != 0) && prev (n/10))) (t+4) (3^k%10^(t+4)) = true).card = 324*9^t
  have transfer (s : ℕ) : ((orbit s).filter fun (x : ℕ) => (Nat.rec (motive := fun _ => ℕ → Bool) (fun (_ : ℕ) => true) (fun _ prev (n : ℕ) => (n%10 != 0) && prev (n/10))) (s+4) x = true).card =
      ((Finset.range (500*10^s)).filter fun (k : ℕ) => (Nat.rec (motive := fun _ => ℕ → Bool) (fun (_ : ℕ) => true) (fun _ prev (n : ℕ) => (n%10 != 0) && prev (n/10))) (s+4) (3^k%10^(s+4)) = true).card := by
    dsimp only [orbit]
    rw [Finset.filter_image,Finset.card_image_of_injOn]
    apply (show Set.InjOn (fun k : ℕ => 3^k%10^(s+4)) (↑(Finset.range (500*10^s)):Set ℕ) by
      simpa only [zero_add] using suffix_injective s 0).mono
    exact Finset.filter_subset _ _
  rw [←transfer]
  let A := (orbit 0).filter (fun (x : ℕ) => (Nat.rec (motive := fun _ => ℕ → Bool) (fun (_ : ℕ) => true) (fun _ prev (n : ℕ) => (n%10 != 0) && prev (n/10))) 4 x = true)
  have hA : A.card=324 := (transfer 0).trans base_census
  have eq := block_filter t (orbit 0) (fun _ => orbit_zero_lt)
  rw [←orbit_extension] at eq
  rw [eq,blocks_card _ _ (fun _ h => orbit_zero_lt (Finset.mem_filter.mp h).1),hA,words_card]

/-- The exact surviving fraction for the growing suffix checks in the residual criterion. -/
theorem suffix_fraction (t : ℕ) :
    (((Finset.range (500*10^t)).filter fun k => (Nat.rec (motive := fun _ => ℕ → Bool) (fun (_ : ℕ) => true) (fun _ prev (n : ℕ) => (n%10 != 0) && prev (n/10))) (t+4) (3^k)).card : ℚ)/(500*10^t) =
      (81/125 : ℚ)*(9/10)^t := by
  let clean : ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → Bool) (fun (_ : ℕ) => true) (fun _ prev (n : ℕ) => (n%10 != 0) && prev (n/10))
  change (((Finset.range (500*10^t)).filter fun (k : ℕ) => (Nat.rec (motive := fun _ => ℕ → Bool) (fun (_ : ℕ) => true) (fun _ prev (n : ℕ) => (n%10 != 0) && prev (n/10))) (t+4) (3^k) = true).card : ℚ)/(500*10^t) =
          (81/125 : ℚ)*(9/10)^t
  have hh := periodic_census t
  change ((Finset.range (500*10^t)).filter fun (k : ℕ) => (Nat.rec (motive := fun _ => ℕ → Bool) (fun (_ : ℕ) => true) (fun _ prev (n : ℕ) => (n%10 != 0) && prev (n/10))) (t+4) (3^k%10^(t+4)) = true).card = _ at hh
  have hm (n : ℕ) : clean (t+4) (n%10^(t+4)) = clean (t+4) n := clean_mod (t+4) n
  simp_rw [clean_mod (t+4)] at hh
  rw [hh, Nat.cast_mul, Nat.cast_pow, div_pow]
  push_cast
  ring

end OMA.R_oeis_a238939_R3

namespace OMA.R_oeis_a238939_R3

/-- Offsets of zeroless powers in any requested interval of exponents. -/
theorem window_bound (t start N : ℕ) (hN : N ≤ 500*10^t) :
    8*((fun (start N : ℕ) => (Finset.range N).filter fun k => 0 ∉ Nat.digits 10 (3^(start+k))) start N).card+1 ≤ 9^(t+5) := by
  let suffixes : ℕ → Finset ℕ := Nat.rec (motive := fun _ => Finset ℕ) ({0} : Finset ℕ) (fun _ prev => insert 0 (((Finset.Icc 1 9) ×ˢ prev).image (fun p => p.1+10*p.2)))
  let hits : ℕ → ℕ → Finset ℕ := fun (start N : ℕ) => (Finset.range N).filter fun k => 0 ∉ Nat.digits 10 (3^(start+k))
  change 8*(hits start N).card+1 ≤ 9^(t+5)
  have hc : (hits start N).card ≤ (suffixes (t+4)).card := by
    apply Finset.card_le_card_of_injOn (fun k => 3^(start+k) % 10^(t+4))
    · intro k hk
      exact suffixes_contain_remainders _ _ (Finset.mem_filter.mp hk).2
    · apply (suffix_injective t start).mono
      intro k hk
      exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hk).1) hN)
  exact (by omega : 8*(hits start N).card+1 ≤ 8*(suffixes (t+4)).card+1).trans (suffixes_card (t+4))

/-- A uniform power-saving estimate with the digit-alphabet exponent log_10(9). -/
theorem power_saving (start N : ℕ) (hN : 0<N) :
    8*(((fun (start N : ℕ) => (Finset.range N).filter fun k => 0 ∉ Nat.digits 10 (3^(start+k))) start N).card : ℝ)+1 ≤ 59049*(N:ℝ)^(Real.logb 10 9) := by
  let hits : ℕ → ℕ → Finset ℕ := fun (start N : ℕ) => (Finset.range N).filter fun k => 0 ∉ Nat.digits 10 (3^(start+k))
  change 8*((hits start N).card : ℝ)+1 ≤ 59049*(N:ℝ)^(Real.logb 10 9)
  let t := Nat.log 10 N
  have hu := Nat.lt_pow_succ_log_self (by decide : 1<10) N
  have hb : N ≤ 500*10^t := by
    change N < 10^(t+1) at hu
    rw [pow_succ] at hu
    omega
  have hw := window_bound t start N hb
  rw [pow_add] at hw
  have realWindow : 8*((hits start N).card : ℝ)+1 ≤ 59049*(9:ℝ)^t := by
    rw [mul_comm 59049]
    exact_mod_cast (show 8*(hits start N).card+1 ≤ 9^t*59049 from hw)
  have hpow : (9:ℝ)^t=((10:ℝ)^t)^(Real.logb 10 9) := by
    rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤10),mul_comm,Real.rpow_mul_natCast (by norm_num)]
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
  rw [hpow] at realWindow
  apply realWindow.trans
  gcongr
  · exact (Real.logb_pos (by norm_num) (by norm_num)).le
  · exact_mod_cast (Nat.pow_log_le_self 10 hN.ne')

/-- In arbitrarily positioned long intervals, the fraction of zeroless exponents tends to zero. -/
theorem uniform_density_zero (shift : ℕ → ℕ) :
    Filter.Tendsto (fun N : ℕ => (((fun (start N : ℕ) => (Finset.range N).filter fun k => 0 ∉ Nat.digits 10 (3^(start+k))) (shift N) N).card : ℝ)/N) Filter.atTop (nhds 0) := by
  let hits : ℕ → ℕ → Finset ℕ := fun (start N : ℕ) => (Finset.range N).filter fun k => 0 ∉ Nat.digits 10 (3^(start+k))
  change Filter.Tendsto (fun N : ℕ => ((hits (shift N) N).card : ℝ)/N) Filter.atTop (nhds 0)
  have hα : Real.logb 10 9 < 1 := (Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)).mpr (by norm_num)
  have hlim : Filter.Tendsto (fun N : ℕ => (N:ℝ)^(-(1-Real.logb 10 9))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have hz := hlim.const_mul 59049
  rw [mul_zero] at hz
  apply squeeze_zero' _ _ hz
  · filter_upwards with N; positivity
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hn
    have hN : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have h := power_saving (shift N) N (by omega)
    have ee : (N:ℝ)^(-(1-Real.logb 10 9))=(N:ℝ)^(Real.logb 10 9)/N := by
      rw [show -(1-Real.logb 10 9)=Real.logb 10 9-1 by ring,Real.rpow_sub hN,Real.rpow_one]
    rw [ee, mul_div_assoc']
    apply (div_le_div_iff_of_pos_right hN).mpr
    have : 0 ≤ ((hits (shift N) N).card : ℝ) := by positivity
    linarith

end OMA.R_oeis_a238939_R3

namespace OMA.R_oeis_a238939_R3

/-- Split the digits into an exactly m-place low word and the remaining high word. -/
theorem split_digits (m n : ℕ) (hn : 10^m≤n) : 0 ∉ Nat.digits 10 n ↔
    (Nat.rec (motive := fun _ => ℕ → Bool) (fun (_ : ℕ) => true) (fun _ prev (n : ℕ) => (n%10 != 0) && prev (n/10))) m n = true ∧ 0 ∉ Nat.digits 10 (n/10^m) := by
  let clean : ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → Bool) (fun (_ : ℕ) => true) (fun _ prev (n : ℕ) => (n%10 != 0) && prev (n/10))
  change 0 ∉ Nat.digits 10 n ↔
        clean m n = true ∧ 0 ∉ Nat.digits 10 (n/10^m)
  induction m generalizing n with
  | zero => simp [clean]
  | succ m ih =>
    have hn0 : n≠0 := by
      have : 0<10^(m+1) := by positivity
      omega
    have hd : 10^m≤n/10 := (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa [pow_succ] using hn)
    rw [Nat.digits_eq_cons_digits_div (by decide) hn0,List.mem_cons,not_or]
    have step : clean (m+1) n = ((n%10 != 0) && clean m (n/10)) := rfl
    rw [ih _ hd,step,Bool.and_eq_true_iff]
    simp only [bne_iff_ne]
    rw [pow_succ',←Nat.div_div_eq_div_mul]
    aesop

theorem fits_power (k : ℕ) (hk : 68<k) : 10^((fun (k : ℕ) => Nat.log 10 k+4) k)≤3^k := by
  let width : ℕ → ℕ := fun (k : ℕ) => Nat.log 10 k+4
  change 10^(width k)≤3^k
  have large (n : ℕ) (hn : 12≤n) : 10000*n≤3^n := by
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; omega
  have p := Nat.pow_log_le_self 10 (show k≠0 by omega)
  have mul := Nat.mul_le_mul_right 10000 p
  calc
    10^(width k) = 10^(Nat.log 10 k)*10000 := by dsimp only [width]; rw [pow_add]; rfl
    _ ≤ 10000*k := by simpa [mul_comm] using mul
    _ ≤ 3^k := large _ (by omega)

theorem registered_range (k : ℕ) (hk : k≤68) :
    0 ∉ Nat.digits 10 (3^k) ↔ k ∈ (({0,1,2,3,4,5,6,7,8,9,11,12,13,14,19,23,24,26,27,28,31,34,68} : Finset ℕ)) := by
  let known : Finset ℕ := ({0,1,2,3,4,5,6,7,8,9,11,12,13,14,19,23,24,26,27,28,31,34,68} : Finset ℕ)
  change 0 ∉ Nat.digits 10 (3^k) ↔ k ∈ known
  interval_cases k <;> decide

theorem known_bounded {k : ℕ} (hk : k∈(({0,1,2,3,4,5,6,7,8,9,11,12,13,14,19,23,24,26,27,28,31,34,68} : Finset ℕ))) : k≤68 := by
  let known : Finset ℕ := ({0,1,2,3,4,5,6,7,8,9,11,12,13,14,19,23,24,26,27,28,31,34,68} : Finset ℕ)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  omega

def H1 : Prop := ∀ n : ℕ, 68<2*n → (Nat.rec (motive := fun _ => ℕ → Bool) (fun (_ : ℕ) => true) (fun _ prev (n : ℕ) => (n%10 != 0) && prev (n/10))) ((fun (k : ℕ) => Nat.log 10 k+4) (2*n)) (3^(2*n)) = true →
    0 ∈ Nat.digits 10 (3^(2*n)/10^((fun (k : ℕ) => Nat.log 10 k+4) (2*n)))

def H2 : Prop := ∀ n : ℕ, 68<2*n+1 → (Nat.rec (motive := fun _ => ℕ → Bool) (fun (_ : ℕ) => true) (fun _ prev (n : ℕ) => (n%10 != 0) && prev (n/10))) ((fun (k : ℕ) => Nat.log 10 k+4) (2*n+1)) (3^(2*n+1)) = true →
    0 ∈ Nat.digits 10 (3^(2*n+1)/10^((fun (k : ℕ) => Nat.log 10 k+4) (2*n+1)))

theorem necessary (h : type_of% @OMA.S_oeis_a238939.main) : H1 ∧ H2 := by
  let clean : ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → Bool) (fun (_ : ℕ) => true) (fun _ prev (n : ℕ) => (n%10 != 0) && prev (n/10))
  let known : Finset ℕ := ({0,1,2,3,4,5,6,7,8,9,11,12,13,14,19,23,24,26,27,28,31,34,68} : Finset ℕ)
  let width : ℕ → ℕ := fun (k : ℕ) => Nat.log 10 k+4
  have ks : (known : Set ℕ) = {0,1,2,3,4,5,6,7,8,9,11,12,13,14,19,23,24,26,27,28,31,34,68} := by
    simp [known]
  rw [← ks] at h
  have later (k : ℕ) (hk : 68<k) (hc : clean (width k) (3^k) = true) :
      0 ∈ Nat.digits 10 (3^k/10^(width k)) := by
    by_contra hh
    have hd := (split_digits _ _ (fits_power k hk)).mpr ⟨hc,hh⟩
    have hm : 3^k ∈ {m : ℕ | (∃ i,m=3^i) ∧ 0 ∉ Nat.digits 10 m} := ⟨⟨k,rfl⟩,hd⟩
    rw [h] at hm
    obtain ⟨i,hi,he⟩ := hm
    have heq : i=k := (Nat.pow_right_injective (by decide : 1<3)) he
    have := known_bounded hi
    omega
  exact ⟨fun n => later (2*n),fun n => later (2*n+1)⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238939.main := by
  let known : Finset ℕ := ({0,1,2,3,4,5,6,7,8,9,11,12,13,14,19,23,24,26,27,28,31,34,68} : Finset ℕ)
  intro h1 h2
  have ks : (known : Set ℕ) = {0,1,2,3,4,5,6,7,8,9,11,12,13,14,19,23,24,26,27,28,31,34,68} := by
    simp [known]
  rw [← ks]
  ext m
  constructor
  · rintro ⟨⟨k,rfl⟩,cleaned⟩
    refine ⟨k,?_,rfl⟩
    by_cases small : k≤68
    · exact (registered_range _ small).mp cleaned
    have big : 68<k := by omega
    have hs := (split_digits _ _ (fits_power _ big)).mp cleaned
    rcases Nat.even_or_odd' k with ⟨j,h|h⟩
    · subst k; exact (hs.2 (h1 j big hs.1)).elim
    · subst k; exact (hs.2 (h2 j big hs.1)).elim
  · rintro ⟨k,hk,rfl⟩
    exact ⟨⟨k,rfl⟩,(registered_range _ (known_bounded hk)).mpr hk⟩

end OMA.R_oeis_a238939_R3
