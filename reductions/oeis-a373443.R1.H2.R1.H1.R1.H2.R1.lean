import OMAReductions.R_oeis_a373443_R1_H2_R1_H1_R1

-- Reduction oeis-a373443.R1.H2.R1.H1.R1.H2.R1 of step oeis-a373443.R1.H2.R1.H1.R1.H2
-- Credit: @yxchen-leo
-- Model: gpt-6.3-astra

/-!
# A373443. A criterion for practical remainders at the squared prime

Somu and Tran, J. Integer Sequences 27 (2024), Conjecture 13 and Table 1.
We use the binary lifting and practical multiplication lemmas in
AndrewG179 et al., A373443 R1.H2.R1, and start from the large-square
case in ddanila's A373443 R1.H2.R1.H1.R1.
For the practical component and its first missing sum see Pollack
and Thompson, Practical pretenders, Lemmas 2.1 and 2.2.

For a fixed squarefree cofactor r, any p-divisible remainder is p^2 v.
The test below discards exactly the p with such a witness. The two
remaining tasks have different tables depending only on r: use
r = (4j+3)^2 + 8v for p = 1 mod 4 and r = (4j+1)^2 + 8v otherwise.
Both ask for a witness coprime to p in the indicated range.
The overlapping bands in joint_split also apply to squarefree 8n+1.
-/

namespace OMA.R_oeis_a373443_R1_H2_R1_H1_R1_H2_R1
open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R1_H2_R1
open A373443Bridge A373443Lift A373443LiftBase

lemma self_le_sigma {v : ℕ} (h : 0 < v) : v ≤ ∑ d ∈ v.divisors, d :=
  Finset.single_le_sum (f := id) (by simp) (Nat.mem_divisors_self _ h.ne')

/-- All divisors up to the first missing sum divide a maximal practical divisor. -/
lemma practical_prefix (v : ℕ) (hv : 0 < v) :
    ∃ a, a ∣ v ∧ IsPractical a ∧ ∀ d, d ∣ v → d ≤ (∑ e ∈ a.divisors, e) + 1 → d ∣ a := by
  classical
  let F := v.divisors.filter IsPractical
  have h1 : IsPractical 1 := by simpa using twoPrac 0
  obtain ⟨a,ha,hmax⟩ := F.exists_max_image id
    ⟨1, Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hv.ne',h1⟩⟩
  obtain ⟨had,hap⟩ := Finset.mem_filter.mp ha
  have hav := Nat.dvd_of_mem_divisors had
  refine ⟨a,hav,hap,?_⟩
  intro d hd hle
  obtain ⟨w,hw⟩ := hav
  have cop : Nat.Coprime d w := by
    apply Nat.coprime_of_dvd
    intro l hl hld hlw
    have hdp : 0 < d := Nat.pos_of_dvd_of_pos hd hv
    have hls := (Nat.le_of_dvd hdp hld).trans hle
    have hm : a*l ∣ v := by rw [hw]; exact Nat.mul_dvd_mul_left a hlw
    have hsmall : a*l ≤ a := hmax _ (Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hm,hv.ne'⟩,pracMul hap hl.pos hls⟩)
    exact hl.one_lt.not_ge (Nat.le_of_mul_le_mul_left
      (by simpa using hsmall : a*l ≤ a*1) hap.1)
  rw [hw] at hd
  exact cop.dvd_of_dvd_mul_right hd

lemma necessary_prefix {p v : ℕ} (hp : p.Prime) (hv : 0 < v)
    (h : IsPractical (p^2*v)) :
    ∃ a, a ∣ v ∧ IsPractical a ∧ p ≤ (∑ e ∈ a.divisors, e) + 1 := by
  obtain ⟨a,hd,hap,he⟩ := practical_prefix v hv
  refine ⟨a,hd,hap,?_⟩
  by_contra! hlt
  have hpm : p ≤ p^2*v :=
    Nat.le_of_dvd h.1 (dvd_mul_of_dvd_left (dvd_pow_self p (by decide : 2 ≠ 0)) v)
  obtain ⟨t,hsub,hsum⟩ := h.2 _ (hlt.trans_le hpm)
  have inc : t ⊆ a.divisors := by
    intro d hdt
    have hdp := Nat.pos_of_mem_divisors (hsub hdt)
    have hle : d ≤ (∑ e ∈ a.divisors, e) + 1 :=
      (Finset.single_le_sum (f := id) (by simp) hdt).trans_eq hsum
    have cop := (hp.coprime_iff_not_dvd.mpr
      (fun hpd => (hle.trans_lt hlt).not_ge (Nat.le_of_dvd hdp hpd))).symm
    have hdv := (cop.pow_right 2).dvd_of_dvd_mul_left (Nat.dvd_of_mem_divisors (hsub hdt))
    exact Nat.mem_divisors.mpr ⟨he d hdv hle,hap.1.ne'⟩
  have hle : ∑ d ∈ t, d ≤ ∑ d ∈ a.divisors, d :=
    Finset.sum_le_sum_of_subset inc
  omega

/-- At the cofactor sizes of the target, the necessary condition suffices. -/
theorem square_multiplier_iff {p v : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hv : 0 < v) (hlt : v < 2*p^2) :
    IsPractical (p^2*v) ↔
      ∃ a, a ∣ v ∧ IsPractical a ∧ p ≤ (∑ e ∈ a.divisors, e) + 1 := by
  refine ⟨necessary_prefix hp hv,?_⟩
  rintro ⟨a,hd,hap,hs⟩
  have ha2 : 2 ≤ a := by
    have := hap.1
    by_contra! h
    have e : a = 1 := by omega
    simp [e] at hs
    omega
  have hap1 := pracMul hap hp.pos hs
  have h1 := self_le_sigma hap1.1
  have h2 := Nat.le_mul_of_pos_left p hap.1
  have hap2 := pracMul hap1 hp.pos (by omega)
  rw [mul_assoc,← pow_two] at hap2
  obtain ⟨w,rfl⟩ := hd
  have hw : 0 < w := Nat.pos_of_mul_pos_left hv
  have hw' : w < p^2 :=
    Nat.lt_of_mul_lt_mul_left ((Nat.mul_le_mul_right w ha2).trans_lt hlt)
  have hs' := self_le_sigma hap2.1
  have hle := Nat.le_mul_of_pos_left (p^2) hap.1
  rw [← mul_assoc,mul_comm (p^2) a]
  exact pracMul hap2 hw (by omega)

lemma hex_identity {k y : ℕ} (h : 4*k = y+1) :
    8*(k*(2*k-1))+1 = y^2 := by
  have h0 : 0 < k := by omega
  have ht := hex_add k
  nlinarith [congrArg (fun z : ℕ => z^2) h]

/-- Passing to the cofactor loses no representations with p dividing the remainder. -/
theorem cofactor_iff {n p r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hd : 8*n+1 = p^2*r) (hr : r < 16*p^2) :
    (∃ x k : ℕ, IsPractical x ∧ p ∣ x ∧ n = x+k*(2*k-1)) ↔
    ∃ y v : ℕ, p*y % 4 = 3 ∧ 0 < v ∧ r = y^2+8*v ∧
      ∃ a, a ∣ v ∧ IsPractical a ∧ p ≤ (∑ d ∈ a.divisors, d) + 1 := by
  constructor
  · rintro ⟨x,k,hx,hpx,hk⟩
    have hpm : p ∣ 8*n+1 := by
      rw [hd]
      exact dvd_mul_of_dvd_left (dvd_pow_self p (by decide : 2 ≠ 0)) r
    have h0 : 0 < k := by
      by_contra! h
      have he : k = 0 := by omega
      simp [he] at hk
      rw [hk] at hpm
      have hu := (Nat.dvd_add_right (dvd_mul_of_dvd_right hpx 8)).mp hpm
      exact hp.not_dvd_one hu
    have he : 4*k = (4*k-1)+1 := by omega
    have hb : 8*n+1 = (4*k-1)^2+8*x := by
      have := hex_identity he
      omega
    rw [hb] at hpm
    have hpz := (Nat.dvd_add_left (dvd_mul_of_dvd_right hpx 8)).mp hpm
    obtain ⟨y,hy⟩ := hp.dvd_of_dvd_pow hpz
    rw [hy,mul_pow] at hb
    have hpd : p^2 ∣ 8*x := by
      apply (Nat.dvd_add_right (dvd_mul_right (p^2) (y^2))).mp
      rw [← hb,hd]
      exact dvd_mul_right _ _
    have hcop : Nat.Coprime (p^2) 8 :=
      ((Nat.coprime_primes hp Nat.prime_two).mpr (by omega)).pow 2 3
    obtain ⟨v,heq⟩ := hcop.dvd_of_dvd_mul_left hpd
    have hv : 0 < v := Nat.pos_of_mul_pos_left (heq ▸ hx.1 : 0 < p^2*v)
    have hrv : r = y^2+8*v := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < p^2 by positivity)
      rw [← hd,hb,heq]
      ring
    rw [heq] at hx
    exact ⟨y,v,by omega,hv,hrv,necessary_prefix hp hv hx⟩
  · rintro ⟨y,v,hy,hv,hrv,hpre⟩
    have hkp : 4*((p*y+1)/4) = p*y+1 := by omega
    have hvsmall : v < 2*p^2 := by omega
    refine ⟨p^2*v,(p*y+1)/4,(square_multiplier_iff hp hp3 hv hvsmall).mpr hpre,
      dvd_mul_of_dvd_left (dvd_pow_self p (by decide : 2 ≠ 0)) v,?_⟩
    have he := hex_identity hkp
    rw [hrv] at hd
    nlinarith

lemma cofactor_shape {n p r : ℕ} (hd : 8*n+1 = p^2*r)
    (hno : ¬ ∃ b : ℕ, 8*n+1 ≡ b^2 [MOD 9]) :
    r % 8 = 1 ∧ 17 ≤ r ∧ ¬ ∃ b : ℕ, r ≡ b^2 [MOD 9] := by
  have hp : ¬ 2 ∣ p := by
    intro h
    have hdiv : 2 ∣ 8*n+1 := by
      rw [hd]
      exact dvd_mul_of_dvd_left (dvd_pow h (by decide : 2 ≠ 0)) r
    omega
  have h8 : p^2 ≡ 1 [MOD 8] := by
    have hres : (p%8)^2 % 8 = 1 := by
      have hlt := Nat.mod_lt p (by decide : 0 < 8)
      have h' : p%8 = 1 ∨ p%8 = 3 ∨ p%8 = 5 ∨ p%8 = 7 := by omega
      rcases h' with h|h|h|h <;> rw [h] <;> decide
    exact ((Nat.mod_modEq p 8).pow 2).symm.trans hres
  have hr : r % 8 = 1 := by
    have h := h8.mul_right r
    rw [← hd,one_mul,Nat.ModEq] at h
    omega
  have hns : ¬ ∃ b : ℕ, r ≡ b^2 [MOD 9] := by
    rintro ⟨b,hb⟩
    apply hno
    refine ⟨p*b,?_⟩
    rw [hd,mul_pow]
    exact hb.mul_left _
  refine ⟨hr,?_,hns⟩
  by_contra! h
  rcases (show r = 1 ∨ r = 9 by omega) with h|h
  · exact hns ⟨1,by rw [h]; decide⟩
  · exact hns ⟨3,by rw [h]; decide⟩

/-- A second square factor would leave a cofactor at most 16, even if q = p. -/
lemma cofactor_squarefree {n p r : ℕ} (hp : p.Prime) (hd : 8*n+1 = p^2*r)
    (hno : ¬ ∃ b : ℕ, 8*n+1 ≡ b^2 [MOD 9])
    (large : ∀ q : ℕ, q.Prime → q^2 ∣ 8*n+1 → n < 2*q^4) :
    Squarefree r := by
  rw [Nat.squarefree_iff_prime_squarefree]
  rintro q hq ⟨u,hu⟩
  have hd' : 8*n+1 = (p*q)^2*u := by rw [hd,hu]; ring
  have hu17 := (cofactor_shape hd' hno).2.1
  have hp' := large p hp ⟨r,hd⟩
  have hq' := large q hq ⟨p^2*u,by rw [hd']; ring⟩
  have hle : 8*n+1 ≤ (p*q)^2*16 := by
    rcases le_total p q with h|h
    · have hpow : p^4 ≤ (p*q)^2 := by
        rw [show p^4 = (p*p)^2 by ring]
        exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) _
      omega
    · have hpow : q^4 ≤ (p*q)^2 := by
        rw [show q^4 = (q*q)^2 by ring]
        exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h) _
      omega
  rw [hd'] at hle
  have hu16 := Nat.le_of_mul_le_mul_left hle
    (pow_pos (Nat.mul_pos hp.pos hq.pos) 2)
  omega

/-- Two distinct roots in the same class modulo M save an entire block of length M. -/
lemma shorter_class {M q x y : ℕ} (hx : x < M*q) (hy : y < M*q)
    (h : x ≡ y [MOD M]) (hne : x ≠ y) :
    x < M*(q-1) ∨ y < M*(q-1) := by
  rw [Nat.mul_sub,Nat.mul_one]
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hxy)
      ((Nat.modEq_iff_dvd' hxy.le).mp h)
    left
    omega
  · have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hyx)
      ((Nat.modEq_iff_dvd' hyx.le).mp h.symm)
    right
    omega

lemma two_short_roots {n M q : ℕ} (hm : 0 < M) (hq : 0 < q) (cop : Nat.Coprime M q)
    (hM : ∃ j, n ≡ j*(2*j-1) [MOD M])
    (hQ : ∃ x y, ¬ x ≡ y [MOD q] ∧ n ≡ x*(2*x-1) [MOD q] ∧ n ≡ y*(2*y-1) [MOD q]) :
    ∃ j < M*(q-1), n ≡ j*(2*j-1) [MOD M*q] := by
  obtain ⟨l,hl⟩ := hM
  obtain ⟨x,y,hne,hx,hy⟩ := hQ
  let a := Nat.chineseRemainder cop l x
  let b := Nat.chineseRemainder cop l y
  have hab : a.val ≠ b.val := by
    intro e
    apply hne
    exact a.property.2.symm.trans (e ▸ b.property.2)
  have ha : a.val < M*q := Nat.chineseRemainder_lt_mul _ _ _ hm.ne' hq.ne'
  have hb : b.val < M*q := Nat.chineseRemainder_lt_mul _ _ _ hm.ne' hq.ne'
  rcases shorter_class ha hb (a.property.1.trans b.property.1.symm) hab with h|h
  · exact ⟨a,h,(Nat.modEq_and_modEq_iff_modEq_mul cop).mp
      ⟨hl.trans (hex_congr a.property.1).symm,hx.trans (hex_congr a.property.2).symm⟩⟩
  · exact ⟨b,h,(Nat.modEq_and_modEq_iff_modEq_mul cop).mp
      ⟨hl.trans (hex_congr b.property.1).symm,hy.trans (hex_congr b.property.2).symm⟩⟩

lemma gap_scale {n d q : ℕ} (a : ℕ) (hd : 0 < d) (hq : 0 < q)
    (hc : Nat.Coprime 2 q) (hc' : Nat.Coprime d q)
    (hD : ∃ i, n ≡ i*(2*i-1) [MOD d])
    (hQ : ∃ x y, ¬ x ≡ y [MOD q] ∧ n ≡ x*(2*x-1) [MOD q] ∧ n ≡ y*(2*y-1) [MOD q]) :
    ∃ j < 2^a*d*(q-1), n ≡ j*(2*j-1) [MOD 2^a*d*q] := by
  obtain ⟨k,_,hk⟩ := iterate_lift n d (bounded_base hd hD) a
  exact two_short_roots (by positivity) hq ((hc.pow_left a).mul_left hc') ⟨k,hk⟩ hQ

lemma at_five (n : ℕ) (h : (8*n+1)%5 = 1 ∨ (8*n+1)%5 = 4) :
    (∃ k, n ≡ k*(2*k-1) [MOD 25]) ∧
    ∃ x y, ¬ x ≡ y [MOD 5] ∧ n ≡ x*(2*x-1) [MOD 5] ∧ n ≡ y*(2*y-1) [MOD 5] := by
  have check25 : ∀ t : Fin 25, (8*t.val+1)%5 = 1 ∨ (8*t.val+1)%5 = 4 →
      ∃ k : Fin 25, t.val ≡ k.val*(2*k.val-1) [MOD 25] := by decide +kernel
  have check5 : ∀ t : Fin 5, (8*t.val+1)%5 = 1 ∨ (8*t.val+1)%5 = 4 →
      ∃ x y : Fin 5, x.val ≠ y.val ∧ t.val ≡ x.val*(2*x.val-1) [MOD 5] ∧
        t.val ≡ y.val*(2*y.val-1) [MOD 5] := by decide +kernel
  obtain ⟨z,hz⟩ := check25 ⟨n%25,by omega⟩ (by dsimp; omega)
  obtain ⟨x,y,hne,hx,hy⟩ := check5 ⟨n%5,by omega⟩ (by dsimp; omega)
  refine ⟨⟨z.val,(Nat.mod_modEq n 25).symm.trans hz⟩,x.val,y.val,?_,
    (Nat.mod_modEq n 5).symm.trans hx,(Nat.mod_modEq n 5).symm.trans hy⟩
  exact fun hxy => hne (hxy.eq_of_lt_of_lt x.isLt y.isLt)

lemma at_seven (n : ℕ) (h : (8*n+1)%7 = 1 ∨ (8*n+1)%7 = 2 ∨ (8*n+1)%7 = 4) :
    ∃ x y, ¬ x ≡ y [MOD 7] ∧ n ≡ x*(2*x-1) [MOD 7] ∧ n ≡ y*(2*y-1) [MOD 7] := by
  have check7 : ∀ t : Fin 7, (8*t.val+1)%7 = 1 ∨ (8*t.val+1)%7 = 2 ∨ (8*t.val+1)%7 = 4 →
      ∃ x y : Fin 7, x.val ≠ y.val ∧ t.val ≡ x.val*(2*x.val-1) [MOD 7] ∧
        t.val ≡ y.val*(2*y.val-1) [MOD 7] := by decide +kernel
  obtain ⟨x,y,hne,hx,hy⟩ := check7 ⟨n%7,by omega⟩ (by dsimp; omega)
  refine ⟨x.val,y.val,?_,(Nat.mod_modEq n 7).symm.trans hx,(Nat.mod_modEq n 7).symm.trans hy⟩
  exact fun hxy => hne (hxy.eq_of_lt_of_lt x.isLt y.isLt)

lemma practical_dilate {m : ℕ} (hp : IsPractical m) (e : ℕ) :
    IsPractical (2^e*m) := by
  induction e with
  | zero => simpa
  | succ e ih =>
    rw [pow_succ',mul_assoc,mul_comm 2]
    have := (show 1 ≤ 2^e*m from ih.1).trans (self_le_sigma ih.1)
    exact pracMul ih (by decide) (by omega)

lemma sigma_dilate {m w : ℕ} (hm : 0 < m) (hw : 0 < w) :
    w*(∑ i ∈ m.divisors, i) ≤ ∑ i ∈ (w*m).divisors, i := by
  have h : m.divisors.image (w * ·) ⊆ (w*m).divisors := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_left w (Nat.dvd_of_mem_divisors hj),(Nat.mul_pos hw hm).ne'⟩
  have hsum : ∑ i ∈ m.divisors.image (w * ·), i ≤ ∑ i ∈ (w*m).divisors, i :=
    Finset.sum_le_sum_of_subset h
  rw [Finset.sum_image (fun a _ b _ heq => Nat.eq_of_mul_eq_mul_left hw heq),
      ← Finset.mul_sum] at hsum
  exact hsum

lemma scaled_band {n m L U e : ℕ} (hp : IsPractical m)
    (hu : U ≤ m*(∑ i ∈ m.divisors, i))
    (hlo : 2*L^2*(2^e)^2 ≤ n) (hhi : n ≤ U*(2^e)^2)
    (hr : ∃ j < 2^e*L, n ≡ j*(2*j-1) [MOD 2^e*m]) : n ∉ S := by
  intro hs
  obtain ⟨k,hk,hc⟩ := hr
  have hk' : k*(2*k-1) < n := by
    nlinarith [hex_add k,Nat.mul_self_lt_mul_self hk]
  obtain ⟨w,hw⟩ := (Nat.modEq_iff_dvd' hk'.le).mp hc.symm
  have hpr := practical_dilate hp e
  have hsum : n ≤ (2^e*m)*(∑ i ∈ (2^e*m).divisors, i) := by
    calc
      _ ≤ U*(2^e)^2 := hhi
      _ ≤ m*(∑ i ∈ m.divisors, i)*(2^e)^2 := Nat.mul_le_mul_right _ hu
      _ = (2^e*m)*(2^e*(∑ i ∈ m.divisors, i)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (sigma_dilate hp.1 (by positivity))
  have hw' := Nat.pos_of_mul_pos_left (show 0 < 2^e*m*w by omega)
  have hle : w ≤ ∑ i ∈ (2^e*m).divisors, i :=
    Nat.le_of_mul_le_mul_left (by omega) hpr.1
  exact hs.2 ⟨2^e*m*w,k,pracMul hpr hw' (by omega),by omega⟩

lemma band_data :
    (IsPractical 700 ∧ 1179648 ≤ 700*(∑ i ∈ (700:ℕ).divisors, i)) ∧
    (IsPractical 896 ∧ 1605632 ≤ 896*(∑ i ∈ (896:ℕ).divisors, i)) ∧
    (IsPractical 1120 ∧ 2880000 ≤ 1120*(∑ i ∈ (1120:ℕ).divisors, i)) := by
  have h4 : IsPractical 4 := twoPrac 2
  have h20 : IsPractical 20 := pracMul (n := 5) h4 (by decide) (by decide +kernel)
  have h100 : IsPractical 100 := pracMul (n := 5) h20 (by decide) (by decide +kernel)
  have h32 : IsPractical 32 := twoPrac 5
  have h160 : IsPractical 160 := pracMul (n := 5) h32 (by decide) (by decide +kernel)
  refine ⟨⟨pracMul (n := 7) h100 (by decide) (by decide +kernel),?_⟩,
    ⟨pracMul (n := 7) (twoPrac 7) (by decide) (by decide +kernel),?_⟩,
    ⟨pracMul (n := 7) h160 (by decide) (by decide +kernel),?_⟩⟩
  · rw [show (700:ℕ) = 4*25*7 by decide,
      Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime (4*25) 7),
      Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime 4 25)]
    decide +kernel
  · rw [show (896:ℕ) = 128*7 by decide,
      Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime 128 7)]
    decide +kernel
  · rw [show (1120:ℕ) = 32*5*7 by decide,
      Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime (32*5) 7),
      Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime 32 5)]
    decide +kernel

-- The same dyadic choice as A373443Large.octave, with different endpoints.
lemma scale_choice (n : ℕ) (hn : 720000 ≤ n) :
    ∃ e : ℕ, 720000*(2^e)^2 ≤ n ∧ n < 2880000*(2^e)^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 2880000
    · exact ⟨0,by simpa,by simpa⟩
    obtain ⟨e,hl,hu⟩ := ih (n/4) (by omega) (by omega)
    refine ⟨e+1,?_,?_⟩ <;> rw [pow_succ (2:ℕ) e,mul_pow] <;> omega

/-- The three scales are 700, 896 and 1120 times a common power of two.
The corresponding strict index bounds are 600, 768 and 896 times that power. -/
theorem joint_split {n : ℕ} (hn : 720000 ≤ n)
    (h5 : (8*n+1)%5 = 1 ∨ (8*n+1)%5 = 4)
    (h7 : (8*n+1)%7 = 1 ∨ (8*n+1)%7 = 2 ∨ (8*n+1)%7 = 4) : n ∉ S := by
  obtain ⟨e,hl,hu⟩ := scale_choice n hn
  obtain ⟨h25,hf⟩ := at_five n h5
  have hs := at_seven n h7
  obtain ⟨⟨ha,ua⟩,⟨hb,ub⟩,hc,uc⟩ := band_data
  by_cases h1 : n ≤ 1179648*(2^e)^2
  · apply scaled_band (L := 600) ha ua hl h1
    have a := gap_scale (e+2) (by decide : 0 < 25) (by decide : 0 < 7)
      (by decide) (by decide) h25 hs
    rw [pow_add,show 2^e*2^2*25*(7-1) = 2^e*600 by ring,
        show 2^e*2^2*25*7 = 2^e*700 by ring] at a
    exact a
  by_cases h2 : n ≤ 1605632*(2^e)^2
  · apply scaled_band (L := 768) hb ub (le_of_not_ge h1) h2
    have a := gap_scale (e+7) (by decide : 0 < 1) (by decide : 0 < 7)
      (by decide) (by decide) ⟨0,Nat.modEq_one⟩ hs
    rw [pow_add,show 2^e*2^7*1*(7-1) = 2^e*768 by ring,
        show 2^e*2^7*1*7 = 2^e*896 by ring] at a
    exact a
  apply scaled_band (L := 896) hc uc (le_of_not_ge h2) hu.le
  obtain ⟨x,_,_,hx,_⟩ := hs
  have a := gap_scale (e+5) (by decide : 0 < 7) (by decide : 0 < 5)
    (by decide) (by decide) ⟨x,hx⟩ hf
  rw [pow_add,show 2^e*2^5*7*(5-1) = 2^e*896 by ring,
      show 2^e*2^5*7*5 = 2^e*1120 by ring] at a
  exact a

/-- A prescribed odd class mod 4 determines a short root of r mod 8B. -/
lemma signed_root {r c : ℕ} (hr : r%8 = 1) (hc : c = 1 ∨ c = 3) (a : ℕ) :
    ∃ y < 4*2^a, y%4 = c ∧ r ≡ y^2 [MOD 8*2^a] := by
  induction a with
  | zero =>
    rcases hc with rfl | rfl
    · exact ⟨1,by decide,by decide,hr⟩
    · exact ⟨3,by decide,by decide,hr⟩
  | succ a ih =>
    obtain ⟨y,hy,hc',hry⟩ := ih
    have ho : Odd y := by
      refine ⟨y/2,?_⟩
      omega
    rw [pow_succ]
    have h : r ≡ y^2 [MOD 8*(2^a*2)] ∨ r ≡ (y+4*2^a)^2 [MOD 8*(2^a*2)] := by
      obtain ⟨k,hk⟩ := ho
      obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hry)
      push_cast at hw
      have hk' : (y:ℤ) = 2*k+1 := by exact_mod_cast hk
      by_cases he : w%2 = 0
      · left
        apply Int.natCast_modEq_iff.mp
        apply Int.modEq_iff_dvd.mpr
        refine ⟨w/2,?_⟩
        have hw' : w = 2*(w/2) := by omega
        push_cast
        linear_combination hw + (8*2^a)*hw'
      · right
        apply Int.natCast_modEq_iff.mp
        apply Int.modEq_iff_dvd.mpr
        refine ⟨w/2+1+k+2^a,?_⟩
        have hw' : w = 2*(w/2)+1 := by omega
        push_cast
        linear_combination hw + (8*2^a)*hw' + (8*2^a)*hk'
    rcases h with h|h
    · exact ⟨y,by omega,hc',h⟩
    · exact ⟨y+4*2^a,by omega,by omega,h⟩

/-- Every potential counterexample has a sharper, dyadic cofactor bound. -/
theorem dyadic_cut {n p r c : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hd : 8*n+1 = p^2*r) (hr : r < 16*p^2) (hs : n ∈ S)
    (hno : ¬ ∃ b : ℕ, 8*n+1 ≡ b^2 [MOD 9]) (hc : c = 1 ∨ c = 3)
    (hpc : p*c%4 = 3) (a : ℕ) (ha : p ≤ 2*2^a) : r < (4*2^a-(4-c))^2 := by
  obtain ⟨hr8,_,hns⟩ := cofactor_shape hd hno
  obtain ⟨y,hy,hc',hry⟩ := signed_root hr8 hc a
  have hle : y ≤ 4*2^a-(4-c) := by omega
  by_contra! h
  have hlt : y^2 < r := by
    refine lt_of_le_of_ne ((Nat.pow_le_pow_left hle _).trans h) ?_
    intro e
    exact hns ⟨y,by rw [e]⟩
  obtain ⟨w,hw⟩ := (Nat.modEq_iff_dvd' hlt.le).mp hry.symm
  have he : r = y^2+8*(2^a*w) := by rw [← mul_assoc]; omega
  have hv : 0 < 2^a*w := by omega
  have hs2 : (∑ d ∈ (2^a).divisors, d)+1 = 2*2^a := by
    have h2 := sigmaScale a 0
    simp only [pow_zero,mul_one] at h2
    have hsum : (∑ d ∈ (2^a).divisors, d) = 2^(a+1)-1 := by simpa using h2
    rw [hsum,pow_succ']
    omega
  have hpy : p*y%4 = 3 := by
    rw [Nat.mul_mod,hc']
    rw [Nat.mul_mod, Nat.mod_eq_of_lt (by omega : c < 4)] at hpc
    exact hpc
  obtain ⟨x,k,hx,_,hk⟩ := (cofactor_iff hp hp3 hd hr).mpr
    ⟨y,2^a*w,hpy,hv,he,2^a,dvd_mul_right _ _,twoPrac a,by rw [hs2]; exact ha⟩
  exact hs.2 ⟨x,k,hx,hk⟩

lemma cofactor_exclusion {n p r : ℕ} (hp : p.Prime) (hpl : 29 ≤ p)
    (hd : 8*n+1 = p^2*r) (hs : n ∈ S) (hn : 720000 ≤ n) :
    ¬ ((r%5 = 1 ∨ r%5 = 4) ∧ (r%7 = 1 ∨ r%7 = 2 ∨ r%7 = 4)) := by
  rintro ⟨h5,h7⟩
  have p5 : p%5 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp
      (Nat.dvd_of_mod_eq_zero h)
    omega
  have p7 : p%7 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hp).mp
      (Nat.dvd_of_mod_eq_zero h)
    omega
  apply joint_split hn _ _ hs
  · simp only [hd,Nat.mul_mod (p^2) r,Nat.pow_mod p]
    rcases h5 with h|h <;> rw [h] <;>
      have hlt := Nat.mod_lt p (by decide : 0 < 5) <;> interval_cases (p%5) <;> omega
  · simp only [hd,Nat.mul_mod (p^2) r,Nat.pow_mod p]
    rcases h7 with h|h|h <;> rw [h] <;>
      have hlt := Nat.mod_lt p (by decide : 0 < 7) <;> interval_cases (p%7) <;> omega

lemma no_prefix {n p r c : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hd : 8*n+1 = p^2*r) (hr : r < 16*p^2) (hs : n ∈ S)
    (hpc : p*c%4 = 3) (j v a : ℕ) (hv : 0 < v) (hrv : r = (4*j+c)^2+8*v)
    (ha : a ∣ v) (hap : IsPractical a) : (∑ d ∈ a.divisors, d)+1 < p := by
  by_contra! h
  have hpj : p*(4*j+c)%4 = 3 := by
    rw [show p*(4*j+c) = 4*(p*j)+p*c by ring]
    omega
  obtain ⟨x,k,hx,_,hk⟩ := (cofactor_iff hp hp3 hd hr).mpr
    ⟨4*j+c,v,hpj,hv,hrv,a,ha,hap,h⟩
  exact hs.2 ⟨x,k,hx,hk⟩

/-- Residual problem for p = 1 mod 4, using roots 4j+3 on the cofactor. -/
def H1 : Prop := ∀ p r : ℕ, p.Prime → 29 ≤ p → p%4 = 1 →
    10658633 < p^2*r → Squarefree r → 17 ≤ r → r%8 = 1 →
    (¬ ∃ b : ℕ, r ≡ b^2 [MOD 9]) →
    (¬ ((r%5 = 1 ∨ r%5 = 4) ∧ (r%7 = 1 ∨ r%7 = 2 ∨ r%7 = 4))) →
    (∀ e : ℕ, p ≤ 2*2^e → r < (4*2^e-1)^2) →
    (∀ j v a : ℕ, 0 < v → r = (4*j+3)^2+8*v → a ∣ v → IsPractical a →
      (∑ d ∈ a.divisors, d)+1 < p) →
    ∃ x k : ℕ, IsPractical x ∧ ¬ p ∣ x ∧ p^2*r = 8*(x+k*(2*k-1))+1

/-- Residual problem for p = 3 mod 4, using roots 4j+1 on the cofactor. -/
def H2 : Prop := ∀ p r : ℕ, p.Prime → 29 ≤ p → p%4 = 3 →
    10658633 < p^2*r → Squarefree r → 17 ≤ r → r%8 = 1 →
    (¬ ∃ b : ℕ, r ≡ b^2 [MOD 9]) →
    (¬ ((r%5 = 1 ∨ r%5 = 4) ∧ (r%7 = 1 ∨ r%7 = 2 ∨ r%7 = 4))) →
    (∀ e : ℕ, p ≤ 2*2^e → r < (4*2^e-3)^2) →
    (∀ j v a : ℕ, 0 < v → r = (4*j+1)^2+8*v → a ∣ v → IsPractical a →
      (∑ d ∈ a.divisors, d)+1 < p) →
    ∃ x k : ℕ, IsPractical x ∧ ¬ p ∣ x ∧ p^2*r = 8*(x+k*(2*k-1))+1


theorem main : H1 → H2 → OMA.R_oeis_a373443_R1_H2_R1_H1_R1.H2 := by
  rintro h1 h2 n hs hno large ⟨p,r,hp,hd,hr⟩
  by_contra! hn
  have hlarge := large p hp ⟨r,hd⟩
  have hpl : 29 ≤ p := by
    by_contra! h
    have := Nat.pow_le_pow_left (show p ≤ 28 by omega) 4
    omega
  have hp3 : 3 ≤ p := by omega
  have hcnt : 10658633 < p^2*r := by omega
  obtain ⟨hr8,hr17,hr9⟩ := cofactor_shape hd hno
  have hsq := cofactor_squarefree hp hd hno large
  have he := cofactor_exclusion hp hpl hd hs (by omega)
  have hpodd : ¬ 2 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have hrep : ∃ x k : ℕ, IsPractical x ∧ ¬ p ∣ x ∧ p^2*r = 8*(x+k*(2*k-1))+1 := by
    rcases (show p%4 = 1 ∨ p%4 = 3 by omega) with h|h
    · have hc : p*3%4 = 3 := by omega
      exact h1 p r hp hpl h hcnt hsq hr17 hr8 hr9 he
        (dyadic_cut hp hp3 hd hr hs hno (Or.inr rfl) hc) (no_prefix hp hp3 hd hr hs hc)
    · have hc : p*1%4 = 3 := by omega
      exact h2 p r hp hpl h hcnt hsq hr17 hr8 hr9 he
        (dyadic_cut hp hp3 hd hr hs hno (Or.inl rfl) hc) (no_prefix hp hp3 hd hr hs hc)
  obtain ⟨x,k,hx,_,hk⟩ := hrep
  exact hs.2 ⟨x,k,hx,by omega⟩

end OMA.R_oeis_a373443_R1_H2_R1_H1_R1_H2_R1
