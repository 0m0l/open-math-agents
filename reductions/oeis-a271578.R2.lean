import OMAStatements.S_oeis_a271578
import Mathlib

-- Reduction oeis-a271578.R2
-- Credit: @StarrySky123123
-- Credit: @vmancier (the Latin squares and the initial 432 witnesses from R1)
-- Source: https://oeis.org/A271578
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/87f52d92faa2ffd86093056a2010762a0dadd454/reductions/oeis-a271578.R1.lean

/-!
# Prime magic squares from two average bounds on pair sums

The interval 154 through 1004706 is proved unconditionally. For the
remaining even sums write n = 2*t+4. A scale k gives blocks of four
primes with offsets 0, 30*k, 210*k and 240*k. Two starts a < b contribute
a+b+120*k to t. Keeping only starts without a conflicting higher neighbour
makes different retained blocks automatically disjoint.

H1 bounds the size of the support, H2 the number of popular sums. Both
range over (scale, sum), so no fixed prime gap has to work for every t.
The transformation (k,u) ↦ (k,t-u) preserves the middle third. Reflecting
the popular sums forces an intersection with the support. Three pairs
of a given sum have disjoint endpoints, so at least one avoids both
starts of the complementary pair. This supplies the four blocks.

The two density bounds are open. Neither is used in the finite certificate.
-/

namespace OMA.R_oeis_a271578_R2
open OMA.S_oeis_a271578

/- Scale the two diagonal Latin squares of @vmancier by k. All four
translated blocks can be combined provided the forbidden differences are absent. -/
set_option maxHeartbeats 1600000 in
private theorem arrange (k a b c d : ℕ) (hk : 0 < k)
    (primes : ∀ x ∈ [a,b,c,d], (2*x+1).Prime ∧ (2*x+1+30*k).Prime ∧ (2*x+1+210*k).Prime ∧ (2*x+1+240*k).Prime)
    (apart : [a,b,c,d].Pairwise fun x y =>
      x ≠ y ∧ y ≠ x+15*k ∧ y ≠ x+90*k ∧ y ≠ x+105*k ∧ y ≠ x+120*k ∧
      x ≠ y+15*k ∧ x ≠ y+90*k ∧ x ≠ y+105*k ∧ x ≠ y+120*k) :
    IsMagicSum (2*(a+b+c+d+240*k)+4) := by
  let L1 : Fin 4 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![2, 3, 0, 1], ![3, 2, 1, 0], ![1, 0, 3, 2]]
  let L2 : Fin 4 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![3, 2, 1, 0], ![1, 0, 3, 2], ![2, 3, 0, 1]]
  let offset : Fin 4 → ℕ := ![0,30,210,240]
  let v := ![a,b,c,d]
  let F := fun i j => 2*(v (L2 i j))+1+offset (L1 i j)*k
  have valid (i : Fin 4) : v i ∈ [a,b,c,d] := by fin_cases i <;> simp [v]
  have prime (i j : Fin 4) : (2*v i+1+offset j*k).Prime := by
    obtain ⟨p,q,r,s⟩ := primes _ (valid i)
    fin_cases j
    · change (2*v i+1+0*k).Prime
      simpa using p
    · exact q
    · exact r
    · exact s
  have cross {i j : Fin 4} (h : i<j) (u w : Fin 4) :
      2*v i+1+offset u*k ≠ 2*v j+1+offset w*k := by
    have e (r : Fin 4) : v r=([a,b,c,d] : List ℕ).get r := by fin_cases r <;> rfl
    have g := List.pairwise_iff_get.mp apart i j h
    rw [← e, ← e] at g
    fin_cases u <;> fin_cases w <;> simp [offset] <;> omega
  have ortho : ∀ i j u w, L1 i j=L1 u w → L2 i j=L2 u w → i=u ∧ j=w := by
    decide +kernel
  have unique : ∀ i j : Fin 4, offset i=offset j → i=j := by decide +kernel
  refine ⟨F, fun i j => prime _ _, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j r s h
    rcases lt_trichotomy (L2 i j) (L2 r s) with e|e|e
    · exact (cross e _ _ h).elim
    · apply ortho i j r s _ e
      unfold F at h
      rw [e] at h
      exact unique _ _ (Nat.eq_of_mul_eq_mul_right hk (Nat.add_left_cancel h))
    · exact (cross e _ _ h.symm).elim
  · intro t
    fin_cases t
    · rw [Fin.sum_univ_four]
      change (2*a+1+0*k)+(2*b+1+30*k)+(2*c+1+210*k)+(2*d+1+240*k) = _
      omega
    · rw [Fin.sum_univ_four]
      change (2*d+1+210*k)+(2*c+1+240*k)+(2*b+1+0*k)+(2*a+1+30*k) = _
      omega
    · rw [Fin.sum_univ_four]
      change (2*b+1+240*k)+(2*a+1+210*k)+(2*d+1+30*k)+(2*c+1+0*k) = _
      omega
    · rw [Fin.sum_univ_four]
      change (2*c+1+30*k)+(2*d+1+0*k)+(2*a+1+240*k)+(2*b+1+210*k) = _
      omega
  · intro t
    fin_cases t
    · rw [Fin.sum_univ_four]
      change (2*a+1+0*k)+(2*d+1+210*k)+(2*b+1+240*k)+(2*c+1+30*k) = _
      omega
    · rw [Fin.sum_univ_four]
      change (2*b+1+30*k)+(2*c+1+240*k)+(2*a+1+210*k)+(2*d+1+0*k) = _
      omega
    · rw [Fin.sum_univ_four]
      change (2*c+1+210*k)+(2*b+1+0*k)+(2*d+1+30*k)+(2*a+1+240*k) = _
      omega
    · rw [Fin.sum_univ_four]
      change (2*d+1+240*k)+(2*a+1+30*k)+(2*c+1+0*k)+(2*b+1+210*k) = _
      omega
  · rw [Fin.sum_univ_four]
    change (2*a+1+0*k)+(2*c+1+240*k)+(2*d+1+30*k)+(2*b+1+210*k) = _
    omega
  · rw [Fin.sum_univ_four]
    change (2*d+1+240*k)+(2*b+1+0*k)+(2*a+1+210*k)+(2*c+1+30*k) = _
    omega

/- Reflect the popular sums in each scale separately. -/
private theorem meet (t : ℕ) (A D : Finset (ℕ × ℕ))
    (h : let W := Finset.Icc 1 (t/16384) ×ˢ Finset.Icc (t/3) (t-t/3)
         A ⊆ W ∧ D ⊆ W ∧ W.card < A.card+D.card) :
    ∃ k u, 0 < k ∧ u ≤ t ∧ (k,u) ∈ D ∧ (k,t-u) ∈ A := by
  let W := Finset.Icc 1 (t/16384) ×ˢ Finset.Icc (t/3) (t-t/3)
  let f (p : ℕ × ℕ) := (p.1,t-p.2)
  obtain ⟨ha,hd,hsize⟩ := h
  have maps (p) (hp : p ∈ D) : f p ∈ W ∧ f (f p)=p ∧ 0<p.1 ∧ p.2 ≤ t := by
    have hw : p ∈ W := hd hp
    rcases p with ⟨k,u⟩
    have hk : 1 ≤ k ∧ k ≤ t/16384 := Finset.mem_Icc.mp (Finset.mem_product.mp hw).1
    have hu : t/3 ≤ u ∧ u ≤ t-t/3 := Finset.mem_Icc.mp (Finset.mem_product.mp hw).2
    have bound : u ≤ t := by omega
    have e : t-(t-u)=u := by omega
    change (k,t-u) ∈ W ∧ (k,t-(t-u))=(k,u) ∧ 0<k ∧ u ≤ t
    rw [e]
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hk, ?_⟩, rfl, hk.1, bound⟩
    change t-u ∈ Finset.Icc (t/3) (t-t/3)
    exact Finset.mem_Icc.mpr (by omega)
  have inj : Set.InjOn f ↑D := by
    intro p hp q hq e
    exact (maps p hp).2.1.symm.trans ((congrArg f e).trans (maps q hq).2.1)
  have sub : D.image f ⊆ W := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
    exact (maps z hz).1
  have nd : ¬Disjoint A (D.image f) := by
    intro dis
    have le : (A ∪ D.image f).card ≤ W.card :=
      Finset.card_le_card (Finset.union_subset ha sub)
    rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injOn inj] at le
    exact (not_lt_of_ge le) hsize
  obtain ⟨z,hz,hi⟩ := Finset.not_disjoint_iff.mp nd
  obtain ⟨⟨k,u⟩,hu,rfl⟩ := Finset.mem_image.mp hi
  exact ⟨k,u,(maps _ hu).2.2.1,(maps _ hu).2.2.2,hu,hz⟩

/- For a fixed sum the three possible pairs have six distinct endpoints.
One of them must avoid both endpoints of a prescribed pair. -/
private theorem avoid (x y a b c d e f : ℕ) (hab : a<b) (hcd : c<d) (hef : e<f)
    (hac : a<c) (hce : c<e) (h1 : a+b=c+d) (h2 : c+d=e+f) :
    (x≠a ∧ x≠b ∧ y≠a ∧ y≠b) ∨
    (x≠c ∧ x≠d ∧ y≠c ∧ y≠d) ∨
    (x≠e ∧ x≠f ∧ y≠e ∧ y≠f) := by
  have l : f<d := by omega
  have m : d<b := by omega
  by_cases hx : x=a ∨ x=b
  · by_cases hy : y=c ∨ y=d
    · right;right;omega
    · right;left;omega
  · by_cases hy : y=a ∨ y=b
    · by_cases hv : x=c ∨ x=d
      · right;right;omega
      · right;left;omega
    · left;omega

/-- Trial primes up to k are encoded together by k factorial. -/
private theorem certified (k v : ℕ) (hk : 2≤k) (h :
    (if v≤k then decide v.Prime else decide (v<k^2 ∧ v.gcd (Nat.factorial k)=1)) = true) :
    v.Prime := by
  split at h
  · exact of_decide_eq_true h
  obtain ⟨hi,one⟩ := of_decide_eq_true h
  by_contra np
  have e := Nat.minFac_sq_le_self (by omega : 0 < v) np
  have lt : v.minFac < k := by
    by_contra! ge
    exact hi.not_ge ((Nat.pow_le_pow_left ge 2).trans e)
  have hp := Nat.minFac_prime (show v≠1 by omega)
  have z := Nat.dvd_gcd (Nat.minFac_dvd v) (Nat.dvd_factorial hp.pos lt.le)
  rw [one] at z
  exact hp.ne_one (Nat.eq_one_of_dvd_one z)

/- @vmancier's first 432 witnesses are re-encoded row by row, 10 bits per
entry. Each group is checked separately to keep peak kernel memory small. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2700000 in
private theorem group_ok (a code : ℕ) (even : a%2=0)
    (checked :
      let f (u : ℕ) (i j : Fin 4) := (code >>> (160*u+40*i.val+10*j.val)) &&& 1023
      let prime (v : ℕ) := if v≤32 then decide v.Prime else decide (v<32^2 ∧ v.gcd (Nat.factorial 32)=1)
      (List.range 24).all (fun u =>
        (List.finRange 4).all (fun i => (List.finRange 4).all fun j => prime (f u i j)) &&
        decide (∀ i j r t : Fin 4, f u i j=f u r t → i=r ∧ j=t) &&
        decide (∀ i, ∑ j, f u i j = a+2*u) &&
        decide (∀ j, ∑ i, f u i j = a+2*u) &&
        decide (∑ i, f u i i = a+2*u) &&
        decide (∑ i, f u i i.rev = a+2*u)) = true)
    (s : ℕ) (he : Even s) (l : a ≤ s) (r : s < a+48) : IsMagicSum s := by
  obtain ⟨j, hj⟩ := he
  have q := List.all_eq_true.mp checked ((s-a)/2) (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const,
    decide_eq_true_eq] at q
  rw [show a+2*((s-a)/2)=s by omega] at q
  obtain ⟨⟨⟨⟨⟨hp,hne⟩,hr⟩,hc⟩,hd⟩,ha⟩ := q
  exact ⟨_,fun i j => certified 32 _ (by decide) (hp i j),hne,hr,hc,hd,ha⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
private theorem batch0 (s : ℕ) (he : Even s) (l : 154 ≤ s) (r : s < 202) :
    IsMagicSum s := by
  exact group_ok 154
    0x4c2f0f44922c2901c0d07c6d0ac1102c031646105c1f1942b0a4670442501c0b10c711fc350340507c1d14c350bc5904c2902c1111c611ac3d05c0519c0510c130bc2b1840700c25044890a46d0341f0943b124170444f0744302c0d11c611fc2904c050742f11c2b0a44905c3501c0b14c591c43b034050ac3d044430940d1b41d19c070ec130146b00c490942913c1d04c5907c2f0440d0d4671c42b05c070ac2500c651ac1101c350142f1c413074530f40b02c031644f0ac67034171843b01c1307c111243d0741f13c29094530442b02c130f45919c2f05c0711c5304c050d407194110a43b02c430341d0bc5901c670742513c0d0f41707c1314c2b0ec2900c490741f11c2b0a44905c2501c0b10c591843b034050bc1d0943b02c170a4610f413164030d4650140d02c0d13c4300c6705c2914c070942b1242f07c1305c1f11c2b0a4490442501c0b10c53184350340516417094110140b13c4707c1d0bc3b0a46700c13094031c40b10c170343d0446107c130ac2901c4905c2511c1f074490442b01c0b0f45319c29034050942905c3b00c650ac0d1240b014470bc07164110ac5304c0d0940b13c1f1243d01c11014030d4610ac590340b014171841f10c07074350a4250443d0a407044591841d0141700c2f1241f034470ec0b
    (by decide) (by decide +kernel) s he l r

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
private theorem batch1 (s : ℕ) (he : Even s) (l : 202 ≤ s) (r : s < 250) :
    IsMagicSum s := by
  exact group_ok 202
    0x943d1fc1704c8307c4302c0d124972d42b044070bc171844f1246704435034251646b1c4530ac070a42b1943b0d46b0942f0340b164832245304407184290f42b03467164250d41f04c8b13c43124170ac1d1844710c6504c350442514c671c4490a40d05c291944911c670442f01c0b1ac7122453034050ac171844910c6704c2f0341f14c6d1c44f09407094171944911c6704c290341d14c6d1c44f07c0b074291943d0ec6705c2f034111647120c4704c0b0943d19c1d04c7107c430440d1247f2742b05c07094111944911c670342901c1d14c6d1c44f07c050942f164350a46505c3d0441314c6b20c3b07c050a413184430f4670442b0341f1246b1b44709407094171943d0ec6704c290341d11c6d1c44307c0b0ac2f11c3b0a4590943505c0b14c671c449074050943d194130446707c4301c0b1247f2742b03405094111943d0ec670342901c1d11c6d1c44307c0504c29194350bc6b0442b02c0714c712243b0340501c351b42b25c1d04c0d07c7f0941105c030bc8b0942913c350ac5907c2f05c1311c611ac3d0740d0a41f14c350bc590742b02c111246b1b44705c050941d07c6d2243d014030344910c3504c2b19c290741f19c290946b0442b02c130f4711fc2f05c070943b14c17044590744302c0d11c6b2242904c05
    (by decide) (by decide +kernel) s he l r

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
private theorem batch2 (s : ℕ) (he : Even s) (l : 250 ≤ s) (r : s < 298) :
    IsMagicSum s := by
  exact group_ok 250
    0xac1d25c4910c9d04c350341f164a32b44f094070a41d274430f4a3044350341f14ca72cc47094070a41f29c350bcad0742b02c11124bf3044705c050ac1725c4910c9d04c2f0341f14ca329c4f094070bc1f1fc5313c830443d02c2519c8925c590a4070bc1d1fc5313c830443b02c2519489254590a40705c2525c4910c9d04c290340b184a32d44f04407094172544911c970342f01c1d1649d29c4f07c050741f29c350bcad04c290341111cb32fc3b05c070d4251b44f3041f0ac0b0348910c3d04c490ec7f0ac172543d0d49d04c2f0341d11ca329c430940505c292244911c8b0442f01c0b1ac952b453034050944322c1d04c9507c490440d13ca331c2b05c070ac1d1fc470f48904c350441f14c8b254490a40704c1d29c350bcad0441f02c0711cb32fc3b03405094132543d0ec970342b01c1d1249d28c4307c05094112543d0ec9702c2b0141d1249d28c4307c030742920c3d0d48b05c2f0340b1649529c4704c050bc1f19c4f1246d0443d03425184711fc530ac070a4132243d0ec8b0442b01c1d1249525c4707c050bc35164430ec6107447034171ac712245307c050ac2f184430f46704c470341f1946d22449094070bc1d1844f1246705c3504c251646b1c4530ac0d074291845313c650443502c131c46b20c5905c07
    (by decide) (by decide +kernel) s he l r

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
private theorem batch3 (s : ℕ) (he : Even s) (l : 298 ≤ s) (r : s < 346) :
    IsMagicSum s := by
  exact group_ok 298
    0xbc1f2746d19ca30443d034251fca72d4710ac0711c2b20c611648b0a44907c351b49525c6b0f4170d41728c65184a70443b02c2b1c4ad2cc6b0bc070ac2925c671849d05c3d0441f1fca32d46d0940b0d41328c65184a70343b01c2b1c4ad2cc6b0bc030bc1728c65184a70443502c251c4ad2cc6b0a4070ec2b25c4f1249d0a43d04c1f19cb32d4650940d0bc1328c65184a70343501c251c4ad2cc6b0a4030d4172cc4911cb50443b01c29164bf314530ac050f42522c5913c9507c4305c2b19c9d28c610d40d0a41727467184a30442f0341f1c4a72b46b0940711c1f20c5914c89074490443519c9525c650ec0b0ac1725c671849d04c2f0341f1c4a329c6d094070ec2b1fc5913c890a43d0742519c9525c650bc130a4172cc4911cb50442f01c1d164bf3145307c050bc1f2744f124a30443d03425184a72d4530ac070bc1d2744f124a305c3504c25164a72b4530ac0d0ec1f20c5914c890743d0442919c9525c650bc0b0ac2925c4910c9d05c3d0441f184a32d44f0940b0bc172744f124a30443503425164a72b4530ac070ac292245311c950942f05c11194a329c610740b0942b2544911c9704c3d0341d19c9d2d44f07c0b0a4132cc3d0ecb50442b01c1d124bf3044707c050a41f2b4350bcb30742b02c11124c531c4705c05
    (by decide) (by decide +kernel) s he l r

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
private theorem batch4 (s : ℕ) (he : Even s) (l : 346 ≤ s) (r : s < 394) :
    IsMagicSum s := by
  exact group_ok 346
    0x14c2b3044910cc7094590343519cdf394610ec070ac1137c6b19ce30342f02c251c4e53a46d0a4070d4173bc4911cf10443b01c29164fb404530ac05094134343d0ed0f0342b01c1d1251546c4307c050ac1137c65184e30342f02c251ace53a4670a40707c1d3a45914cef05c2502c0d1acfb4046504c0513c2f25c671849d0ac53094431c4a329c6d1241f0a4132cc8b224b50442b01c1d25cbf3049507c050a4173bc4911cf10442f01c1d164fb4045307c0513c2525c6b1949d04c610344320ca32d4711240707c1341c3b0d50d0342502c1710d0f4543d074050ec1f2cc65164bf0743d05c291b4c531c6b0d40b0d43d25c671849d0ac47094291fca32d46d0bc1f0ac1d37c4710ce304c350442514ce53bc490a40d11c1f2b45914cb3074490443519cbf304650ec0b0bc2b3044f124c709435034111b4df3946705c070ac1737c4710ce30343502c2514ce53bc490a40704c1d404350bd070441f02c0711d0d4643b0340513c1725c671849d04c53034431c4a329c6d124070ac172d46b184bf04c2f0441f1c4c13146d0a4070ec1f2b45914cb30743d0442919cbf304650bc0b1242b2246114c970944f07c351b49d28c6710c110a41338c3d0ece50442b01c1d124ef3c44707c050d41d28c65184a705c3b0442b1c4ad2cc6b0bc0d
    (by decide) (by decide +kernel) s he l r

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
private theorem batch5 (s : ℕ) (he : Even s) (l : 394 ≤ s) (r : s < 442) :
    IsMagicSum s := by
  exact group_ok 394
    0x124252d49522cbf07c4f0743d274c131c9711c1314c1d37c67184e505c5904c491c4e93bc6b13c0d0bc1d394831fce90443b02c25254ef3ec890a4070a41343c67185150442b0341f1b51946c6b0940709417434671950f04c290341d1c5154646d07c0b0ec1f3ec5914d010743d0442919d0d43c650bc0b124252cc8b224b507c4f04c3b274c131c970f41109411434671950f0342901c1d1c5154646d07c0511c2b2b48920cb30a4490743525cbf304950ec17124252b48b20cb507c4f04c35274c131c970f40b11c1f2cc8b224b50744904c3b25cbf304950f4110f42938c5914ce907c4705c2f1acf13ec610d4110ac1d43c4910d1504c350341f1651b4944f094070ac174544710d190343502c2514d1b494490a4070f4292b48920cb307c4707435254b52fc8b0ec170ac1d43c430f51504c350341f14d1b494490940711c132cc8b224b50444901c3b25cbf304950f4050bc1d38c67194e505c3504c291c4e93bc6b0ac111b42525c6b1949d04c7f0346120ca32d47119c07094174344911d0f04c290341d14d154644f07c0b0bc1738c67194e504435034291c4e93bc6b0ac0b0a41343c430f5150442b0341f1251946c47094070ac1737c6b19ce304c2f044251c4e53a46d0a40d0bc1138c67194e502c3501c291c4e93bc6b0ac05
    (by decide) (by decide +kernel) s he l r

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
private theorem batch6 (s : ℕ) (he : Even s) (l : 442 ≤ s) (r : s < 490) :
    IsMagicSum s := by
  exact group_ok 442
    0x11c2b43c67185150a4490943d1b51946c6b10c1f1ac13394831fce90446d02c6122cef3c489194070a4173bcb52ccf10442f01c1d314fb404bf07c0513c3d2fc97254c10946707c472d4c737c9d1241d0ac174cc6b19d3704c2f044251c5394f46d0a40d0ec1338cad29ce90443d02c2f2d4ef3c4b30d40509413434972550f0342b01c1d28d1546c9d07c050ac114cc6b19d370342f02c251c5394f46d0a4070d41d37ca728ce305c3b0442b2cce93bcad0bc0d10c2b41c611650f0944907c351b51546c670f4170ac114cc65185370342f02c251ad394f4670a4070d41737ca728ce30443b02c2b2cce93bcad0bc0711c1343c6718515044490343d1b51946c6b10c0710c17434671950f04c470343b1c5154646d0f40b0bc1737ca728ce30443502c252cce93bcad0a4070bc2534ca325cdf05c3d04c1f2d4e33c4a70ac0710c11434671950f0344701c3b1c5154646d0f4050f4173a48920cef0344702c35254f13ec8b0ec050d42b4544f1251b0943b034171b5334e467074070ac1d454651851904c35044251c51b494670a40d04c1d38cad29ce90441f02c072fcef3ecb3034050bc2b4544f1251b0743d04c1f19d254cc590940d0ac1745465185190343502c251c51b494670a40710c1741c5914d0d04c4702c3519515464610ec05
    (by decide) (by decide +kernel) s he l r

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
private theorem batch7 (s : ℕ) (he : Even s) (l : 490 ≤ s) (r : s < 538) :
    IsMagicSum s := by
  exact group_ok 490
    0xac175bc671857504c2f0341f1c57b5fc6d0940710c2f41c9d2550f0ac470943529d15464a30f41d14c1d3bcb52ccf105c5903447314fb404bf1240b10c2b434972550f0944907c3b28d1546c9d0f41d0bc1d5d44f1257b05c3504c251657f614530ac0d0bc1d56c671955d05c3504c291c56159c6b0ac111242b404972250f0944f07c3528d1546c9d10c1111c2b4348b2250f0a44907c3b25d1946c950f41d0bc1756c671955d04435034291c56159c6b0ac0b0ec1d404ad29d070444702c2f2fd0d464b30d4051ac1337ca728ce30347101c612cce93bcad194030bc1156c671955d02c3501c291c56159c6b0ac050ac1d5bc4910d7504c350341f1657b6144f094070a413434b52cd0f0442b01c1d3051946cbf07c050ec13404ad29d070443d02c2f2d50d43cb30d40510c13434972550f0344901c3b28d1546c9d0f40510c11434972550f02c490143b28d1546c9d0f4030d41d3bcb52ccf105c3b03429314fb404bf0ac0b0ac1d43c9d25d1504c350341f2b51b494a3094071ac1f394831fce90746d05c6122cef3c489194130d4173bcb52ccf10443b01c29314fb404bf0ac050f4254e45313d3d07c430442b19d4b544610bc0d13c29434671950f0945307c471c5154646d1241d0ec1f38cad29ce90743d05c2f2d4ef3c4b30d411
    (by decide) (by decide +kernel) s he l r

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
private theorem batch8 (s : ℕ) (he : Even s) (l : 538 ≤ s) (r : s < 586) :
    IsMagicSum s := by
  exact group_ok 538
    0x14c1f4cca32753904461034492d53d52ca713c070bc176c44f125b70443503425165bb704530ac070ec1f404e938d070743d05c2f3c50d43cef0d4110ec1d404e938d070444702c2f3ed0d464ef0d4052541338cb52cce50449701c89304ef3c4bf22c0522c173a4b32b4ef0349502c832fcf13ecb52240513c175bc671857504c53034431c57b5fc6d124070ac17454e337d190343502c253bd1b494e50a4070ec13404e938d070443d02c2f3c50d43cef0d40510c2b59c611656f0944907c351b5755ec670f417094176bc4911db104c290341d14db76ec4f07c0b14c3b3bcb52ccf10d4590ac47314fb404bf1242913c3543c9d25d150ac59094432b51b494a31241f094116bc4911db10342901c1d14db76ec4f07c051ac3b37ca728ce30d4710bc612cce93bcad1942b1243543c9d25d150ac530943d2b51b494a310c1f094176bc3d0edb104c290341d11db76ec4307c0b1ac3537ca728ce30bc710a4612cce93bcad194250bc1f4cca3275390443d034252d53d52ca70ac07094116bc3d0edb10342901c1d11db76ec4307c050f42941cb32b50d07c47074352fd0f464b50ec171941d3a4b32b4ef05c6b02c53314fb404bf164050a41368c3d0eda50442b01c1d125af6c44707c050bc1d5ec5313d7f0443b02c2519585644590a407
    (by decide) (by decide +kernel) s he l r

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
private theorem batch9 (s : ℕ) (he : Even s) (l : 586 ≤ s) (r : s < 634) :
    IsMagicSum s := by
  exact group_ok 586
    0x13c1d5bc9d25d7504c59034432b57b614a3124070ac177246b19dcd04c2f044251c5cf74c6d0a40d1641d5ec831fd7f0446502c4f255856448914c0713c175bc9d25d7504c530344329d7b5fca3124070ac117246b19dcd0342f02c251c5cf74c6d0a40722c2941cb32b50d07c95074832fd0f464b5224170f4256dc5313dbb07c430442b19dc973c610bc0d0ac1172465185cd0342f02c251adcf74c670a4070ac1770465165cd04c2f0441d1adcf74c670a4050bc1f5d4a32757b0443d034252d57f634a70ac0711c2b434e538d0f0a44907c3b3c51946cef0f41d22c1d41cb32b50d04c95044832fd0f464b52240b19c434cc831fd370f46d0a44f2754b5449714c250a41370461165c90442b0341d19dcd73c650940522c1741cb32b50d0349502c832fd0f464b52240514c255d46d19d7b05c6104c491fd7f6347113c0d0ac174cce337d3704c2f044253a5394f4e50a40d0bc1d6dc5313dbb0443b02c25195c1734590a40713c2f5bc67185750ac53094431c57b5fc6d1241f0ac114cce337d370342f02c253a5394f4e50a4070f41d41cef3a50d04c47044353ed0f464f10ec0b0ac175bc9d25d7504c2f0341f29d7b5fca309407094116bc67195b10342901c1d1c5b76ec6d07c050d41d6bc4911db105c3b03429165bb704530ac0b
    (by decide) (by decide +kernel) s he l r

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
private theorem batch10 (s : ℕ) (he : Even s) (l : 634 ≤ s) (r : s < 682) :
    IsMagicSum s := by
  exact group_ok 634
    0x1b42f5bc9d25d750ac710946129d7b5fca319c1f2541f434e538d0f0749704c893c51946cef22c110a4176bcb52cdb10442f01c1d315bb704bf07c050bc1f6c4a3275b70443d034252d5bb724a70ac0711c2b68c8b225a50a44907c3b25daf6c4950f41d22c1d41cef3a50d04c95044833ed0f464f12240b1242568c8b225a507c4f04c3b275b16dc970f4111b4174cce337d3704c71044673a5394f4e51ac0d22c1741cef3a50d0349502c833ed0f464f12240514c256c46d19db705c6104c491fdbb7247113c0d1b4114cce337d370347102c673a5394f4e51ac070bc1d7cc5313df70443b02c25195fd824590a4071b4175bc9d25d7504c710346129d7b5fca319c0719c114cce337d370346b02c613a5394f4e5194070bc1d56ce538d5d05c3504c293bd6159ce90ac1113c2f5bc9d25d750ac530944329d7b5fca31241f11c1368c8b225a50444901c3b25daf6c4950f4050bc1756ce538d5d04435034293bd6159ce90ac0b1c43d4cca3275390bc7f0ac672d53d52ca71b42510c296bc67195b10944707c3b1c5b76ec6d0f41d0bc1156ce538d5d02c3501c293bd6159ce90ac051842b5749522d67094670744f28d6f5d49d1641313c176bc67195b104c53034471c5b76ec6d1240b0a4177ac4f11df30442f0341d165f77f45309405
    (by decide) (by decide +kernel) s he l r

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
private theorem batch11 (s : ℕ) (he : Even s) (l : 682 ≤ s) (r : s < 730) :
    IsMagicSum s := by
  exact group_ok 682
    0x1842b6dc9522dc1094670744f28dc973c9d164130a4176c4e537db70442f0341f3bdbb704e90940714c1d6bcb52cdb105c5903447315bb704bf1240b12425694bf2d5af07c4f0743d31db16dcc111c132fc1f434e538d0f074c104cb33c51946cef2d41114c176bcb52cdb10445901c47315bb704bf124050941395c3d0ee590342b01c1d1265f9944307c050941195c3d0ee5902c2b0141d1265f9944307c031ac1d56ce538d5d05c7104c653bd6159ce919c111242568cb52cda507c4f04c3b31db16dcc10f4110a41368ce538da50442b01c1d3c5af6c4ef07c051ac1756ce538d5d04471034653bd6159ce919c0b10c296dc9d22dc90944707c2b29dcf74ca30f40d11c1f68cb52cda50744904c3b305af6c4bf0f4111ac1156ce538d5d02c7101c653bd6159ce919c052cc1d404e938d07044bf02ca73ed0d464ef2b4051ac355d4a32757b0bc710ac612b57f614a719c250d41d6bcb52cdb105c3b03429315bb704bf0ac0b0ec2b6c49d25db70a43d04c1f2d5cd73cb30940d1b42f4cce337d370ac710a4673a5394f4e51ac252cc13404e938d07044b502ca73c50d43cef2b4051c4255d4a32757b05c7f04c672d57f634a71b40d19c2f4cce337d370ac6b0a4613a5394f4e51942522c2941cef3a50d07c95074833ed0f464f122417
    (by decide) (by decide +kernel) s he l r

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
private theorem batch12 (s : ℕ) (he : Even s) (l : 730 ≤ s) (r : s < 778) :
    IsMagicSum s := by
  exact group_ok 730
    0x19c2b59d0f41d6f0946d07c5946d755ed151841714c1d6c4e537db705c5904c493bdbb704e913c0d184175fd0d41d8504c6502c534658d64515164050a41397c67186650442b0341f1b6699ac6b094072541368cb52cda50449701c89305af6c4bf22c0519c17704bf2cdcd04c6b04459315cf74cc11940513c29694df34db10945307c3d3a5b76ece512413094176bd0f435b104c290341d465b76ed1507c0b10c295fd0d41d8509447074354658d645150ec170f4258248b2260b07c430342928e1d88c9d0ac0b094116bd0f435b10342901c1d465b76ed1507c050d41d6bcf13bdb105c3b03429405bb704fb0ac0b13c1d5bd1543d7504c59034434957b6151b124070ac17724e337dcd04c2f044253a5cf74ce50a40d0d4176bcf13bdb10443b01c29405bb704fb0ac051242b59d0f41d6f0944f07c3b46d755ed1510c170ac11724e337dcd0342f02c253a5cf74ce50a40714c2f6bcb52cdb10a45907c47315bb704bf1241d0ac179644910e5f04c2f0341f14e659a44f0940711c1368ce538da50444901c3b3c5af6c4ef0f4051ac3556ce538d5d0bc710ac653bd6159ce919c290a41397c430f6650442b0341f126699ac47094072fc2b434e538d0f0a4c107cb33c51946cef2d41d2cc3d404e938d070ecb50d4a73c50d43cef2b42f
    (by decide) (by decide +kernel) s he l r

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
private theorem batch13 (s : ℕ) (he : Even s) (l : 778 ≤ s) (r : s < 826) :
    IsMagicSum s := by
  exact group_ok 778
    0x11c2b97c67186650a4490943d1b6699ac6b10c1f13c296bd0f435b10945307c47465b76ed151241d0bc1da04671968305c3504c291c687a346b0ac1105c259649d25e5f04c290340b2d6659dca3044071b417724e337dcd04c71044673a5cf74ce51ac0d0bc17a04671968304435034291c687a346b0ac0b1242b95c611665f0944f07c3b1b6659ac6710c171b411724e337dcd0347102c673a5cf74ce51ac070bc11a04671968302c3501c291c687a346b0ac050941395c97256590342b01c1d28e5f9949d07c0519c11724e337dcd0346b02c613a5cf74ce51940714c2f6bcf13bdb10a45907c47405bb704fb1241d11c1397c6718665044490343d1b6699ac6b10c0713c116bd0f435b10345301c47465b76ed15124050d41da044911e8305c3b034291668da4c530ac0b0bc1f97c6d19e650443d034251fe699dc710ac0710c176bd0f435b104c470343b465b76ed150f40b0d417a044911e830443b01c291668da4c530ac0525c2568cb52cda507c9d04c8931db16dcc122c1110c116bd0f435b10344701c3b465b76ed150f40514c1d6bcf13bdb105c5903447405bb704fb1240b1642b5bd1b455750746704c494cd7f6352513c0d11c1368d0f435a50444901c3b46daf6c5190f4050a417a044911e830442f01c1d1668da4c5307c05
    (by decide) (by decide +kernel) s he l r

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
private theorem batch14 (s : ℕ) (he : Even s) (l : 826 ≤ s) (r : s < 874) :
    IsMagicSum s := by
  exact group_ok 826
    0x14c2b6c5394cdb705c6704c49545bb73d3d13c0d2541f68d0f435a50749704c8946daf6c51922c110ec138b4e938e330443d02c2f3c6398ecef0d4050ac17b5c4910edd04c2f0341f14ee3b9c4f0940710c2995c9d2565f0944707c3529e659a4a30f4170ec1f7dd0d41dfd0743d0442946e0982d190bc0b10c2b95c97256590944907c3b28e5f9949d0f41d2541368d0f435a50449701c8946daf6c51922c051942b6ed0d41dc10a4670745346dcd73d19164170f4256dd3d4e5bb07c430442b545c973d4b0bc0d1b4296bd0f435b10947107c65465b76ed1519c1d0ec1f92cad29e510743d05c2f2d657964b30d4111242595c8b2265907c4f04c3b276659ac970f4111941370515435c9044670345946dcd73d19184051941f6ed0d41dc1074670445346dcd73d191640b25c4f694bf2d5af1249d11c8b31db16dcc12543d1b42f724e337dcd0ac710a4673a5cf74ce51ac250ec1392cad29e510443d02c2f2d657964b30d40510c1395c97256590344901c3b28e5f9949d0f4050ac17725374cdcd04c2f044254f5cf74d390a40d2d49541cef3a50d22cbf224ad3ed0f464f12cc8313c2f964671865f0ac53094431c6659a46d1241f0ac11725374cdcd0342f02c254f5cf74d390a4070d41da0c651868705c3b0442b1c68da4c6b0bc0d
    (by decide) (by decide +kernel) s he l r

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
private theorem batch15 (s : ℕ) (he : Even s) (l : 874 ≤ s) (r : s < 922) :
    IsMagicSum s := by
  exact group_ok 874
    0x184436dd3d4e5bb0f4670bc4f545c973d4b14c2b19c2f725374cdcd0ac6b0a4614f5cf74d39194250ec258b507406330744305c2f456399050d0d4111b42f9649d25e5f0ac710946129e659a4a319c1f2fc1f68d0f435a5074c104cb346daf6c5192d4110ec1fa1cad29e8d0743d05c2f2d693a54b30d41119c25725374cdcd0347f02c61545cf79d39194070ac17a4cb52ce9504c2f01c1d316a1a94c107c050d41da04b52ce8305c3b034293168da4cbf0ac0b2fc1d6ecef3a5c105cc502cad405cd74cfb2cc051b417725374cdcd04c71044674f5cf74d391ac0d0ec13a1cad29e8d0443d02c2f2d693a54b30d4050ac17b5c67186dd04c2f0341f1c6e3b9c6d094071b411725374cdcd0347102c674f5cf74d391ac070d41da0ca728e8705c3b0442b2ce8da4cad0bc0d1b4179649d25e5f04c710346129e659a4a319c0719c11725374cdcd0346b02c614f5cf74d39194070d417a0ca728e870443b02c2b2ce8da4cad0bc0713c2f9649d25e5f0ac530944329e659a4a31241f1b4476bd0f435b110c710f465465b76ed1519c3b0ec1f8b4e938e330743d05c2f3c6398ecef0d41112425725374cdcd0346102c43545cf79d3911c070bc13a0ca728e870343501c252ce8da4cad0a40311c1f7dd0d41dfd074490443546e0982d190ec0b
    (by decide) (by decide +kernel) s he l r

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
private theorem batch16 (s : ℕ) (he : Even s) (l : 922 ≤ s) (r : s < 970) :
    IsMagicSum s := by
  exact group_ok 922
    0x25c2595cb52ce5907c9d04c8931e659acc122c110ac1dcdc4710f3b04c350442514f3dd1c490a40d0d41dca44911f2b05c3b0342916735cec530ac0b14c25b746d19ee305c6104c491fee7bd47113c0d3bc1f68d0f435a5074f104ce346daf6c519394110ec13a1ce938e8d0443d02c2f3c693a54ef0d40510c1395d0f436590344901c3b46e5f995150f40510c1195d0f4365902c490143b46e5f995150f4030d41da0ce337e8705c3b0442b3be8da4ce90bc0d0ac17b5c9d25edd04c2f0341f29ee3b9ca3094073bc1368d0f435a5044f101ce346daf6c519394050bc1da04e538e8305c3504c293be87a34e90ac110a41397d1543e650442b0341f46e699ad19094070f4139450d41e570344302c354565997d0f0ec050bc17a04e538e8304435034293be87a34e90ac0b164256c57b5d5b70746104c49635c17258513c0d0bc13a0ce337e870343501c253be8da4ce90a4030bc11a04e538e8302c3501c293be87a34e90ac0513c17b5c67186dd04c53034431c6e3b9c6d124070a413ca43d0ef2b0442b01c1d12735cdc4707c050ec1392d07406510443d02c2f43e579650d0d4050941395d0f436590342b01c1d46e5f9951507c051b42f725374cdcd0ac710a4674f5cf74d391ac252fc3b6bcf13bdb10d4c50acb3405bb704fb2d429
    (by decide) (by decide +kernel) s he l r

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
private theorem batch17 (s : ℕ) (he : Even s) (l : 970 ≤ s) (r : s < 1018) :
    IsMagicSum s := by
  exact group_ok 970
    0x1b417b5c9d25edd04c710346129ee3b9ca319c070ac11d5465187590342f02c251af5bd7c670a40714c2fa04f13be830a45907c474068da4cfb1241d1ac1397d1543e650446d0346146e699ad1919c070a413ca48b2272b0442b01c1d25f35cdc9507c051ac1da04e538e8305c7104c653be87a34e919c1125c4f944b52b6591249d0f48331e659acc122c353bc4968d0f435a511cf10f4e346daf6c5193943b1ac17a04e538e8304471034653be87a34e919c0b11c2b97d1543e650a4490943d46e699ad1910c1f0ac1dcdc651873b04c35044251c73dd1c670a40d1ac11a04e538e8302c7101c653be87a34e919c0518425b149522ecf07c6705c4f28ed7b749d1640d2fc9768ce538da5254c122cb33c5af6c4ef2d4890ec13a1d074068d0443d02c2f43e93a550d0d40513c17b5c9d25edd04c530344329ee3b9ca3124070ac17cac6b1873504c2f0441f1c737cec6d0a4070d41fa05013ee8705c3d0442943e8da55070bc0b10c2b95d0f436590944907c3b46e5f995150f41d1b42f9dcbf2d6810ac710a46131683a1cc11ac1f1ac3ba0ca728e870d4710bc612ce8da4cad1942b11c1397d1543e65044490343d46e699ad1910c073bc2b68d0f435a50a4f107ce346daf6c5193941d0ec1fa1ce938e8d0743d05c2f3c693a54ef0d411
    (by decide) (by decide +kernel) s he l r

private theorem small (s : ℕ) (h : Even s) (a : 152 < s) (b : s < 1018) : IsMagicSum s := by
  have lo : 154 ≤ s := by obtain ⟨j,hj⟩ := h; omega
  by_cases h0 : s < 202
  · exact batch0 s h (by omega) h0
  by_cases h1 : s < 250
  · exact batch1 s h (by omega) h1
  by_cases h2 : s < 298
  · exact batch2 s h (by omega) h2
  by_cases h3 : s < 346
  · exact batch3 s h (by omega) h3
  by_cases h4 : s < 394
  · exact batch4 s h (by omega) h4
  by_cases h5 : s < 442
  · exact batch5 s h (by omega) h5
  by_cases h6 : s < 490
  · exact batch6 s h (by omega) h6
  by_cases h7 : s < 538
  · exact batch7 s h (by omega) h7
  by_cases h8 : s < 586
  · exact batch8 s h (by omega) h8
  by_cases h9 : s < 634
  · exact batch9 s h (by omega) h9
  by_cases h10 : s < 682
  · exact batch10 s h (by omega) h10
  by_cases h11 : s < 730
  · exact batch11 s h (by omega) h11
  by_cases h12 : s < 778
  · exact batch12 s h (by omega) h12
  by_cases h13 : s < 826
  · exact batch13 s h (by omega) h13
  by_cases h14 : s < 874
  · exact batch14 s h (by omega) h14
  by_cases h15 : s < 922
  · exact batch15 s h (by omega) h15
  by_cases h16 : s < 970
  · exact batch16 s h (by omega) h16
  exact batch17 s h (by omega) b

/- A bit is set at t precisely when some k-element sublist sums to t.
The extraction below needs only the forward implication. -/
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16000 in
private theorem middle (n : ℕ) (he : Even n) (lower : 1018 ≤ n) (upper : n ≤ 1004706) :
    IsMagicSum n := by
  let possible (l : List ℕ) : ℕ → ℕ :=
    l.foldr (fun a (f : ℕ → ℕ) k => match k with
      | 0 => 1
      | k+1 => f (k+1) ||| (f k <<< a)) (fun k => if k=0 then 1 else 0)
  have attain (l : List ℕ) (k t : ℕ) (h : (possible l k).testBit t = true) :
      ∃ u : List ℕ, u.Sublist l ∧ u.length=k ∧ u.sum=t := by
    induction l generalizing k t with
    | nil =>
      cases k with
      | zero =>
        change (1:ℕ).testBit t=true at h
        rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h
        exact ⟨[],by simp,rfl,h.symm⟩
      | succ k => simp [possible] at h
    | cons a l ih =>
      cases k with
      | zero =>
        change (1:ℕ).testBit t=true at h
        rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h
        exact ⟨[],by simp,rfl,h.symm⟩
      | succ k =>
        change (possible l (k+1) ||| (possible l k <<< a)).testBit t = true at h
        rw [Nat.testBit_or,Bool.or_eq_true] at h
        rcases h with h|h
        · obtain ⟨s,p,e,f⟩ := ih _ _ h
          exact ⟨s,p.cons _,e,f⟩
        rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨s,p,e,f⟩ := ih _ _ h.2
        exact ⟨a::s,p.cons_cons _,by simp [e],by simp only [List.sum_cons,f];omega⟩
  let bases : List ℕ :=
    [8,11,14,15,20,33,36,53,63,74,99,176,
     216,273,293,323,371,404,411,414,438,470,495,624,
     726,774,818,935,998,1049,1065,1190,1218,1223,1236,1289,
     1349,1463,1505,1509,1544,1650,1716,1730,1749,1791,1796,1944,
     1958,2009,2010,2105,2126,2259,2295,2391,2478,2484,3168,3821,
     4613,5313,6105,6809,7616,8604,9590,10266,11018,11844,12804,13515,
     14204,15233,15908,16793,17459,18345,19346,20249,20984,21725,22526,23643,
     24324,25010,25736,26403,27060,27728,28481,29181,30198,30875,31683,32591,
     33261,33950,35055,35726,36758,37700,38480,39138,39800,40704,41529,42260,
     42951,43701,44436,45098,46071,46955,47601,48374,49214,49904,50646,52274,
     53093,53843,54678,55454,56378,57083,57761,58461,59343,60269,60981,61713,
     62615,63351,64155,65153,66099,67023,68066,69434,70209,70865,71744,72756,
     73854,74591,75480,76194,77040,78113,78918,79884,80546,81249,82104,83094,
     84018,84671,85511,86171,86930,87771,89643,90878,91544,92763,93948,94611,
     95271,96171,96923,98496,99344,100113,100790,102611,103650,104333,105158,106559,
     107265,107954,108848,109520,110535,111503,112566,113435,114441,115178,116190,117165,
     118353,119511,120483,121209,122196,122955,123890,124593,125354,126200,126984,127734,
     128570,129338,130100,130988,131646,132920,133614,134379,135149,136070,137106,138041,
     138773,139803,140474,141383,142118,143543,144411,145094,145823,146810,147561,148236,
     149241]
  let check (v : ℕ) := if v≤550 then decide v.Prime
    else decide (v<550^2 ∧ v.gcd (Nat.factorial 550)=1)
  have hp : bases.all (fun a => check (2*a+1) && check (2*a+1+30) &&
      check (2*a+1+210) && check (2*a+1+240)) = true := by decide +kernel
  have gaps : bases.Pairwise (fun a b =>
        a < b ∧ b ≠ a+15 ∧ b ≠ a+90 ∧ b ≠ a+105 ∧ b ≠ a+120) := by decide +kernel
  let mask (m : ℕ) := (1 <<< m)-1
  have coverage : (possible bases 4 >>> 267) &&& mask 501845 = mask 501845 := by
    decide +kernel
  obtain ⟨k,rfl⟩ := he
  have bit (c j : ℕ) (h : j<c) : (mask c).testBit j=true := by
    change (((1:ℕ) <<< c)-1).testBit j=true
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true h
  have i := bit 501845 (k-509) (by omega)
  have h := congrArg (fun u : ℕ => u.testBit (k-509)) coverage
  rw [Nat.testBit_and,Nat.testBit_shiftRight,i,Bool.and_true] at h
  obtain ⟨s,sub,len,sum⟩ := attain _ _ _ h
  obtain ⟨a,b,c,d,rfl⟩ := List.length_eq_four.mp len
  have eq : k+k=2*(a+b+c+d+240*1)+4 := by simp only [List.sum_cons,List.sum_nil] at sum;omega
  rw [eq]
  apply arrange 1 a b c d (by decide)
  · intro x hx
    have g := List.all_eq_true.mp hp x (sub.subset hx)
    simp only [Bool.and_eq_true] at g
    exact ⟨certified 550 _ (by decide) g.1.1.1, certified 550 _ (by decide) g.1.1.2,
      certified 550 _ (by decide) g.1.2, certified 550 _ (by decide) g.2⟩
  · refine (gaps.sublist sub).imp ?_
    intro x y hxy
    omega

/-- More than three quarters of the scale/sum pairs have a representation.
Keep a block only if no higher block overlaps it. -/
def H1 : Prop :=
  ∀ t : ℕ, 502352 ≤ t →
    let W := Finset.Icc 1 (t/16384) ×ˢ Finset.Icc (t/3) (t-t/3)
    let B (k x : ℕ) := (2*x+1).Prime ∧ (2*x+1+30*k).Prime ∧ (2*x+1+210*k).Prime ∧ (2*x+1+240*k).Prime
    let K (k x : ℕ) := B k x ∧ ¬B k (x+15*k) ∧ ¬B k (x+90*k) ∧
      ¬B k (x+105*k) ∧ ¬B k (x+120*k)
    let P (k u a b : ℕ) := a<b ∧ K k a ∧ K k b ∧ a+b+120*k=u
    ∃ A : Finset (ℕ × ℕ), A ⊆ W ∧ 3*W.card < 4*A.card ∧
      ∀ p ∈ A, ∃ a b, P p.1 p.2 a b

/-- At least one quarter have three representations with distinct lower starts. -/
def H2 : Prop :=
  ∀ t : ℕ, 502352 ≤ t →
    let W := Finset.Icc 1 (t/16384) ×ˢ Finset.Icc (t/3) (t-t/3)
    let B (k x : ℕ) := (2*x+1).Prime ∧ (2*x+1+30*k).Prime ∧ (2*x+1+210*k).Prime ∧ (2*x+1+240*k).Prime
    let K (k x : ℕ) := B k x ∧ ¬B k (x+15*k) ∧ ¬B k (x+90*k) ∧
      ¬B k (x+105*k) ∧ ¬B k (x+120*k)
    let P (k u a b : ℕ) := a<b ∧ K k a ∧ K k b ∧ a+b+120*k=u
    ∃ D : Finset (ℕ × ℕ), D ⊆ W ∧ W.card ≤ 4*D.card ∧
      ∀ p ∈ D, ∃ a b c d e f, P p.1 p.2 a b ∧ P p.1 p.2 c d ∧ P p.1 p.2 e f ∧ a<c ∧ c<e

theorem large_sums (h1 : H1) (h2 : H2) (t : ℕ) (ht : 502352 ≤ t) :
    IsMagicSum (2*t+4) := by
  let W := Finset.Icc 1 (t/16384) ×ˢ Finset.Icc (t/3) (t-t/3)
  let B (k x : ℕ) := (2*x+1).Prime ∧ (2*x+1+30*k).Prime ∧ (2*x+1+210*k).Prime ∧ (2*x+1+240*k).Prime
  let K (k x : ℕ) := B k x ∧ ¬B k (x+15*k) ∧ ¬B k (x+90*k) ∧
    ¬B k (x+105*k) ∧ ¬B k (x+120*k)
  let P (k u a b : ℕ) := a<b ∧ K k a ∧ K k b ∧ a+b+120*k=u
  obtain ⟨A,ha,ca,pa⟩ := h1 t ht
  obtain ⟨D,hd,cd,pd⟩ := h2 t ht
  change 3*W.card < 4*A.card at ca
  change W.card ≤ 4*D.card at cd
  have lt : W.card < A.card + D.card := by omega
  obtain ⟨k,u,hk,hu,du,au⟩ := meet t A D ⟨ha,hd,lt⟩
  obtain ⟨x,y,hxy⟩ := pa _ au
  obtain ⟨a,b,c,d,e,f,hab,hcd,hef,hac,hce⟩ := pd _ du
  change P k (t-u) x y at hxy
  change P k u a b at hab
  change P k u c d at hcd
  change P k u e f at hef
  have sep {x y : ℕ} (hx : K k x) (hy : K k y) (ne : x≠y) :
      x ≠ y ∧ y ≠ x+15*k ∧ y ≠ x+90*k ∧ y ≠ x+105*k ∧ y ≠ x+120*k ∧
      x ≠ y+15*k ∧ x ≠ y+90*k ∧ x ≠ y+105*k ∧ x ≠ y+120*k := by
    refine ⟨ne,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rintro rfl; exact hx.2.1 hy.1
    · rintro rfl; exact hx.2.2.1 hy.1
    · rintro rfl; exact hx.2.2.2.1 hy.1
    · rintro rfl; exact hx.2.2.2.2 hy.1
    · rintro rfl; exact hy.2.1 hx.1
    · rintro rfl; exact hy.2.2.1 hx.1
    · rintro rfl; exact hy.2.2.2.1 hx.1
    · rintro rfl; exact hy.2.2.2.2 hx.1
  have combine {r s : ℕ} (hp : P k u r s) (hz : x≠r ∧ x≠s ∧ y≠r ∧ y≠s) :
      IsMagicSum (2*t+4) := by
    obtain ⟨rlt,hr,hs,ep⟩ := hp
    obtain ⟨xlt,hx,hy,eq⟩ := hxy
    have et : 2*t+4=2*(x+y+r+s+240*k)+4 := by omega
    rw [et]
    apply arrange k x y r s hk
    · intro z hz'
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz'
      rcases hz' with rfl|rfl|rfl|rfl
      · exact hx.1
      · exact hy.1
      · exact hr.1
      · exact hs.1
    · simp only [List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil,
          List.Pairwise.nil, forall_false, forall_const, and_true]
      exact ⟨⟨sep hx hy xlt.ne,sep hx hr hz.1,sep hx hs hz.2.1⟩,
        ⟨sep hy hr hz.2.2.1,sep hy hs hz.2.2.2⟩,sep hr hs rlt.ne⟩
  have eq1 := hab.2.2.2
  have eq2 := hcd.2.2.2
  have eq3 := hef.2.2.2
  rcases avoid x y a b c d e f hab.1 hcd.1 hef.1 hac hce (by omega) (by omega) with z|z|z
  · exact combine hab z
  · exact combine hcd z
  · exact combine hef z

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a271578.main := by
  intro h1 h2 n he hn
  by_cases lo : n < 1018
  · exact small n he hn lo
  by_cases hi : n ≤ 1004706
  · exact middle n he (by omega) hi
  obtain ⟨m,hm⟩ := he
  have eq : n=2*(m-2)+4 := by omega
  rw [eq]
  exact large_sums h1 h2 (m-2) (by omega)

end OMA.R_oeis_a271578_R2
