import OMAStatements.S_oeis_a205534
import Mathlib

namespace OMA.Aux205534
open OMA.S_oeis_a205534 Polynomial

lemma pow_rem (p : ℕ) [hp : Fact p.Prime] (ho : p ≠ 2) (z : ℤ)
    (hn : legendreSym p (z^2-4) = -1) :
    ((X+2 : (ZMod p)[X])^(p+1)) %ₘ (X^2-C (z : ZMod p)*X+1) = C (5+2*(z:ZMod p)) := by
  let y : ZMod p := z
  let f : (ZMod p)[X] := X^2-C y*X+1
  have hf : IsMonicOfDegree f 2 := by simpa [f] using isMonicOfDegree_sub_add_two y 1
  have hc : (C (5+2*y)) %ₘ f = C (5+2*y) := by
    apply (modByMonic_eq_self_iff hf.monic).mpr
    exact degree_C_le.trans_lt (by rw [degree_eq_natDegree hf.monic.ne_zero,hf.natDegree_eq]; norm_num)
  change _ %ₘ f = C (5+2*y)
  rw [← hc,← AdjoinRoot.modByMonicHom_mk hf.monic,← AdjoinRoot.modByMonicHom_mk hf.monic]
  congr 1
  let R := AdjoinRoot f
  rcases subsingleton_or_nontrivial R with h|h
  · exact Subsingleton.elim _ _
  let ι := AdjoinRoot.of f
  let t := AdjoinRoot.root f
  let Y := ι y
  have hchar : CharP R p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    change (p:AdjoinRoot f) = 0
    rw [← map_natCast ι, ZMod.natCast_self, map_zero])
  have hfrob (u : ZMod p) : (ι u)^p = ι u := by rw [← map_pow, ZMod.pow_card]
  have h2 : (2:R)^p = 2 := by simpa only [map_ofNat] using hfrob 2
  have h2unit : IsUnit (2:R) := by
    have ht : IsUnit (2:ZMod p) := isUnit_iff_ne_zero.mpr (by
      have : ¬p ∣ 2 := by intro hd; rcases (Nat.dvd_prime Nat.prime_two).mp hd with ha|ha <;> have := hp.out.one_lt <;> omega
      simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp this)
    simpa only [map_ofNat] using ht.map ι
  have hroot := AdjoinRoot.mk_self (f := f)
  change AdjoinRoot.mk f (X^2-C y*X+1) = 0 at hroot
  simp only [map_add,map_sub,map_mul,map_pow,map_one,AdjoinRoot.mk_X,AdjoinRoot.mk_C] at hroot
  change t^2-Y*t+1 = 0 at hroot
  have hdisc : (2*t-Y)^2 = ι (y^2-4) := by
    simp only [map_sub,map_pow,map_ofNat]; dsimp only [Y] at *; linear_combination 4*hroot
  have hχ := legendreSym.eq_pow p (z^2-4)
  rw [hn] at hχ
  push_cast at hχ
  have hχ' : (ι (y^2-4))^(p/2) = -1 := by
    rw [← map_pow,show (y^2-4)^(p/2) = -1 from hχ.symm,map_neg,map_one]
  have he : (2*t-Y)^p = -(2*t-Y) := by
    have ho' := hp.out.eq_two_or_odd.resolve_left ho
    have hh : 2*(p/2)+1 = p := by omega
    calc
      _ = ((2*t-Y)^2)^(p/2) * (2*t-Y) := by rw [←pow_mul, ←pow_succ,hh]
      _ = _ := by rw [hdisc,hχ']; ring
  rw [sub_pow_char, mul_pow, h2, show Y^p=Y from hfrob y] at he
  have ht : t^p = Y-t := h2unit.mul_left_cancel (by linear_combination he)
  simp only [map_pow,map_add,map_ofNat,AdjoinRoot.mk_X,AdjoinRoot.mk_C]
  change (t+2)^(p+1) = 5 + ι (2*y)
  rw [pow_succ,add_pow_char,h2,ht]
  simp only [map_add,map_mul,map_ofNat]
  dsimp only [Y] at *
  linear_combination -hroot

lemma test_iff {p : ℕ} [Fact p.Prime] (ho : p ≠ 2) (y : ℕ) :
    test p y ↔ legendreSym p ((y:ℤ)^2-4) = -1 := by
  simp only [test,kron,if_neg ho, ← jacobiSym.legendreSym.to_jacobiSym]
  refine ⟨And.left,fun h => ⟨h,?_,?_⟩⟩
  · simpa using pow_rem p ho y h
  · have he := pow_rem p ho (-(y:ℤ)) (by simpa using h)
    push_cast at he
    simpa only [map_neg, neg_mul, sub_neg_eq_add, mul_neg, ← sub_eq_add_neg] using he

lemma a_bound (p : ℕ) : a205535 p ≤ p := by
  classical
  let _ (y : ℕ) : Decidable (y ≤ p ∧ test p y) := Classical.propDecidable _
  unfold a205535
  split_ifs with h
  · exact_mod_cast (Nat.find_spec h).1
  · omega

lemma a_le {p y : ℕ} (hy : y ≤ p) (ht : test p y) : a205535 p ≤ y := by
  classical
  let _ (y : ℕ) : Decidable (y ≤ p ∧ test p y) := Classical.propDecidable _
  have H : ∃ z, z ≤ p ∧ test p z := ⟨y,hy,ht⟩
  simpa [a205535,H] using (show (Nat.find H : ℤ) ≤ y by exact_mod_cast Nat.find_min' H ⟨hy,ht⟩)

lemma spec_k {p : ℕ} [Fact p.Prime] (ho : p ≠ 2) :
    1 ≤ leastNonres p ∧ leastNonres p < p ∧
    (legendreSym p (leastNonres p) = -1 ∨ legendreSym p (-(leastNonres p : ℤ)) = -1) := by
  obtain ⟨a,ha⟩ := quadraticChar_exists_neg_one (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  have hpos : 1 ≤ a.val := by
    by_contra! h; have hz : a.val = 0 := by omega
    have : a = 0 := by simpa using hz
    simp [this] at ha
  have hw : legendreSym p a.val = -1 := by simpa [legendreSym] using ha
  let S := {k : ℕ | 1 ≤ k ∧ (jacobiSym (k:ℤ) p = -1 ∨ jacobiSym (-(k:ℤ)) p = -1)}
  have hmem : a.val ∈ S := ⟨hpos,Or.inl (by rwa [← jacobiSym.legendreSym.to_jacobiSym])⟩
  have H := Nat.sInf_mem (show S.Nonempty from ⟨_,hmem⟩)
  change 1 ≤ leastNonres p ∧ _ at H
  exact ⟨H.1,(Nat.sInf_le hmem).trans_lt a.val_lt,by simpa [S,leastNonres,←jacobiSym.legendreSym.to_jacobiSym] using H.2⟩

lemma small_char {p : ℕ} [Fact p.Prime] {z : ℤ} (hz : z.natAbs < leastNonres p) :
    0 ≤ legendreSym p z := by
  by_cases ha : (z : ZMod p) = 0
  · rw [(legendreSym.eq_zero_iff _ _).mpr ha]
  rcases legendreSym.eq_one_or_neg_one p ha with h|h
  · omega
  have hpos : 1 ≤ z.natAbs := by
    by_contra! hn; have hh : z.natAbs = 0 := by omega
    have : z = 0 := by simpa using hh
    simp [this] at ha
  have hk : leastNonres p ≤ z.natAbs := by
    apply Nat.sInf_le
    refine ⟨hpos,?_⟩
    rw [←jacobiSym.legendreSym.to_jacobiSym, ←jacobiSym.legendreSym.to_jacobiSym,←Int.abs_eq_natAbs]
    rcases le_total 0 z with h₁|h₁
    · left; simpa [abs_of_nonneg h₁] using h
    · right; simpa [abs_of_nonpos h₁] using h
  omega

lemma char_one {p : ℕ} [Fact p.Prime] {z : ℤ} (hz : z.natAbs < leastNonres p)
    (h : (z:ZMod p) ≠ 0) : legendreSym p z = 1 := by
  rcases legendreSym.eq_one_or_neg_one p h with hh|hh
  · exact hh
  · linarith [small_char hz]

lemma neg_at_k {p : ℕ} [Fact p.Prime] (ho : p ≠ 2) (hk : 1 < leastNonres p) :
    legendreSym p (leastNonres p) = -1 := by
  have h₁ : legendreSym p (-1) = 1 := char_one (by simpa using hk) (by simp)
  rcases (spec_k ho).2.2 with h|h
  · exact h
  · rwa [neg_eq_neg_one_mul,legendreSym.mul,h₁,one_mul] at h

lemma large_k {p : ℕ} [hp : Fact p.Prime] (ho : p ≠ 2) (hk : 5 ≤ leastNonres p) :
    a205535 p = (leastNonres p : ℤ)-2 := by
  classical
  let _ (y : ℕ) : Decidable (y ≤ p ∧ test p y) := Classical.propDecidable _
  let k := leastNonres p
  have hkp : k < p := (spec_k ho).2.1
  have hk₁ : 5 ≤ k := hk
  have Hk : legendreSym p k = -1 := neg_at_k ho (by omega)
  have hlow : legendreSym p ((k-4 : ℕ) : ℤ) = 1 := by
    apply char_one (by simp [k]; omega)
    rw [Int.cast_natCast]
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega : 0 < k-4) (by omega : k-4 < p)
  have htest : test p (k-2) := by
    apply (test_iff ho _).mpr
    rw [show ((k-2 : ℕ):ℤ)^2-4 = ((k-4:ℕ):ℤ)*(k:ℤ) by
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]; push_cast; ring]
    rw [legendreSym.mul,hlow,Hk,one_mul]
  have H : ∃ z, z ≤ p ∧ test p z := ⟨k-2,by omega,htest⟩
  have hmin (y : ℕ) (hy : y < k-2) : ¬ test p y := by
    intro ht
    have hh := (test_iff ho _).mp ht
    rw [show (y:ℤ)^2-4 = ((y:ℤ)-2)*(y+2) by ring,legendreSym.mul] at hh
    have hl : ((y:ℤ)-2).natAbs < k := by omega
    have hr : ((y:ℤ)+2).natAbs < k := by omega
    linarith [mul_nonneg (small_char hl) (small_char hr)]
  have he : Nat.find H = k-2 := le_antisymm (Nat.find_min' H ⟨by omega,htest⟩)
    (le_of_not_gt (fun h => hmin _ h (Nat.find_spec H).2))
  simp [a205535,H,he,k,Nat.cast_sub (show 2 ≤ leastNonres p by omega)]

lemma big_record_k {p : ℕ} [Fact p.Prime] (ha : 6 < a205535 p) : 5 ≤ leastNonres p := by
  have hp : 6 < p := by have := a_bound p; omega
  have ho : p ≠ 2 := by omega
  have hprior (y : ℕ) (hy : y ≤ 6) : legendreSym p ((y:ℤ)^2-4) ≠ -1 := by
    intro hc
    have := a_le (show y ≤ p by omega) ((test_iff ho y).mpr hc)
    omega
  have htwo : (2:ZMod p) ≠ 0 := by
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hthree : (3:ZMod p) ≠ 0 := by
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 3 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h2 := legendreSym.eq_one_or_neg_one p (a := 2) (by simpa using htwo)
  have h3 := legendreSym.eq_one_or_neg_one p (a := 3) (by simpa using hthree)
  have hv := legendreSym.eq_one_or_neg_one p (a := -1) (by simp)
  have h₀ := hprior 0 (by decide)
  have h₁ := hprior 1 (by decide)
  have h₆ := hprior 6 (by decide)
  norm_num at h₀ h₁ h₆
  rw [show (-4:ℤ) = -1*2*2 by norm_num,legendreSym.mul,legendreSym.mul] at h₀
  rw [show (-3:ℤ) = -1*3 by norm_num,legendreSym.mul] at h₁
  rw [show (32:ℤ) = 2*2*2*2*2 by norm_num] at h₆
  simp only [legendreSym.mul] at h₆
  have hv' : legendreSym p (-1) = 1 := by
    rcases hv with h|h; exact h
    rcases h2 with h₂|h₂ <;> simp [h,h₂] at h₀
  have h2' : legendreSym p 2 = 1 := by
    rcases h2 with h|h; exact h
    simp [h] at h₆
  have h3' : legendreSym p 3 = 1 := by
    rcases h3 with h|h; exact h
    simp [h,hv'] at h₁
  have h4 : legendreSym p 4 = 1 := by rw [show (4:ℤ)=2*2 by decide,legendreSym.mul,h2']; norm_num
  obtain ⟨hpos,_,hneg⟩ := spec_k ho
  by_contra! hk
  have hK : leastNonres p = 1 ∨ leastNonres p = 2 ∨ leastNonres p = 3 ∨ leastNonres p = 4 := by omega
  have hneg' (z : ℤ) : legendreSym p (-z) = legendreSym p z := by
    rw [neg_eq_neg_one_mul,legendreSym.mul,hv',one_mul]
  rw [hneg'] at hneg
  rcases hK with h|h|h|h <;> simp [h,h2',h3',h4] at hneg

end OMA.Aux205534

open OMA.S_oeis_a205534 OMA.Aux205534 in
theorem OMA.solution : type_of% @OMA.S_oeis_a205534.main := by
  intro p ⟨hp,hrecord⟩ ha
  have : Fact p.Prime := ⟨hp⟩
  have hne : p ≠ 2 := by have := a_bound p; omega
  have hkp := big_record_k ha
  have he := large_k hne hkp
  refine ⟨hp,hne,?_⟩
  intro q hq hq' hqp
  have : Fact q.Prime := ⟨hq⟩
  by_contra! hh
  have hqv := large_k hq' (hkp.trans hh)
  have H := hrecord q hq hqp
  omega
