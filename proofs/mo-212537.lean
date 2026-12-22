import OMAStatements.S_mo_212537

namespace OMA.Mo212537
open AddMonoidAlgebra
variable {k M : Type} [Field k] [AddCommMonoid M]

noncomputable def cutMon (w : M →+ ℝ) (hw : ∀ a, 0 ≤ w a) :
    Multiplicative M →* AddMonoidAlgebra k M where
  toFun a := if w a.toAdd = 0 then single a.toAdd 1 else 0
  map_one' := by simp [one_def]
  map_mul' a b := by
    change (if w (a.toAdd + b.toAdd) = 0 then single (a.toAdd + b.toAdd) 1 else 0) = _
    have hz : w (a.toAdd + b.toAdd) = 0 ↔ w a.toAdd = 0 ∧ w b.toAdd = 0 := by
      rw [map_add]
      constructor
      · intro h
        exact ⟨by linarith [hw a.toAdd, hw b.toAdd], by linarith [hw a.toAdd, hw b.toAdd]⟩
      · rintro ⟨h, j⟩
        rw [h, j, add_zero]
    simp only [hz]
    by_cases ha : w a.toAdd = 0 <;> by_cases hb : w b.toAdd = 0 <;>
      simp [ha, hb, single_mul_single]

noncomputable def cut (w : M →+ ℝ) (hw : ∀ a, 0 ≤ w a) :
    AddMonoidAlgebra k M →ₐ[k] AddMonoidAlgebra k M :=
  lift k _ M (cutMon w hw)

theorem cut_single (w : M →+ ℝ) (hw : ∀ a, 0 ≤ w a) (a : M) (r : k) :
    cut w hw (single a r) = if w a = 0 then single a r else 0 := by
  rw [cut, lift_single]
  by_cases h : w a = 0 <;> simp [cutMon, h, smul_single]

theorem cut_apply (w : M →+ ℝ) (hw : ∀ a, 0 ≤ w a) (f : AddMonoidAlgebra k M) (a : M) :
    (cut w hw f).coeff a = if w a = 0 then f.coeff a else 0 := by
  classical
  induction f using AddMonoidAlgebra.induction_on with
  | of b =>
    change (cut w hw (single b 1)).coeff a = _
    rw [cut_single]
    by_cases h : w a = 0 <;> by_cases h' : w b = 0 <;> by_cases e : b = a <;>
      simp_all [coeff_single, AddMonoidAlgebra.of]
  | add x y hx hy =>
    simp only [map_add, coeff_add, Finsupp.add_apply, hx, hy]
    split <;> simp
  | smul r x hx =>
    simp only [map_smul, coeff_smul, Finsupp.smul_apply, hx]
    split <;> simp

variable [IsDomain (AddMonoidAlgebra k M)]

noncomputable def prime (w : M →+ ℝ) (hw : ∀ a, 0 ≤ w a) :
    PrimeSpectrum (AddMonoidAlgebra k M) :=
  ⟨Ideal.comap (cut w hw) ⊥, Ideal.comap_isPrime _ _⟩

theorem mem_prime (w : M →+ ℝ) (hw : ∀ a, 0 ≤ w a) (f : AddMonoidAlgebra k M) :
    f ∈ (prime w hw : PrimeSpectrum (AddMonoidAlgebra k M)).asIdeal ↔
      ∀ a : M, w a = 0 → f.coeff a = 0 := by
  change cut w hw f ∈ (⊥ : Ideal (AddMonoidAlgebra k M)) ↔ _
  rw [Ideal.mem_bot]
  constructor
  · intro h a ha
    simpa [cut_apply, ha] using congrArg (fun g : AddMonoidAlgebra k M => g.coeff a) h
  · intro h
    ext a
    by_cases ha : w a = 0 <;> simp [cut_apply, ha, h]

theorem single_mem_prime (w : M →+ ℝ) (hw : ∀ a, 0 ≤ w a) (a : M) :
    single a (1 : k) ∈ (prime w hw : PrimeSpectrum (AddMonoidAlgebra k M)).asIdeal ↔
      w a ≠ 0 := by
  change cut w hw (single a (1 : k)) ∈ (⊥ : Ideal (AddMonoidAlgebra k M)) ↔ _
  rw [Ideal.mem_bot, cut_single]
  by_cases h : w a = 0 <;> simp [h]


theorem prime_le {u v : M →+ ℝ} {hu : ∀ a, 0 ≤ u a} {hv : ∀ a, 0 ≤ v a}
    (h : ∀ a, v a = 0 → u a = 0) :
    (prime u hu : PrimeSpectrum (AddMonoidAlgebra k M)) ≤ prime v hv := by
  intro f hf
  rw [mem_prime] at hf ⊢
  exact fun a ha => hf a (h a ha)

theorem sum_support (f : AddMonoidAlgebra k M) :
    ∑ a ∈ f.coeff.support, single a (f.coeff a) = f := by
  classical
  ext a
  rw [coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single a]
  · simp
  · intro b hb hba
    simp [coeff_single, hba, Ne.symm hba]
  · intro ha
    simpa using Finsupp.notMem_support_iff.mp ha

theorem mem_of_support (I : Ideal (AddMonoidAlgebra k M)) (f : AddMonoidAlgebra k M)
    (h : ∀ a ∈ f.coeff.support, single a (1 : k) ∈ I) : f ∈ I := by
  rw [← sum_support f]
  apply I.sum_mem
  intro a ha
  have hh := I.mul_mem_left (single 0 (f.coeff a)) (h a ha)
  simpa [single_mul_single] using hh

theorem single_nsmul (b : M) (n : ℕ) :
    single (n • b) (1 : k) = single b 1 ^ n := by
  induction n with
  | zero => simp [one_def]
  | succ n ih =>
    rw [succ_nsmul, pow_succ, ← ih, single_mul_single, one_mul]

theorem member_of_shifted_power (P : Ideal (AddMonoidAlgebra k M)) [P.IsPrime]
    (a b t d : M) (n : ℕ) (h : a + d = n • b + t)
    (ht : single t (1 : k) ∉ P) (ha : single a (1 : k) ∈ P) :
    single b (1 : k) ∈ P := by
  have hmem := P.mul_mem_right (single d (1 : k)) ha
  rw [single_mul_single, mul_one, h] at hmem
  have hmem' : single (n • b) (1 : k) * single t 1 ∈ P := by
    simpa [single_mul_single] using hmem
  rw [single_nsmul] at hmem'
  exact Ideal.IsPrime.mem_of_pow_mem inferInstance _
    ((Ideal.IsPrime.mem_or_mem inferInstance hmem').resolve_right ht)

theorem saturated [IsRightCancelAdd M] {u v : M →+ ℝ} {hu : ∀ a, 0 ≤ u a} {hv : ∀ a, 0 ≤ v a}
    (hshift : ∀ a, u a = 0 → ∃ t, v t = 0 ∧
      ∀ b, u b = 0 → v a ≤ v b → ∃ d, u d = 0 ∧ a + d = b + t)
    (P : PrimeSpectrum (AddMonoidAlgebra k M))
    (hlo : prime u hu ≤ P) (hhi : P ≤ prime v hv) :
    P = prime u hu ∨ P = prime v hv := by
  classical
  by_cases he : P = prime u hu
  · exact Or.inl he
  right
  apply le_antisymm hhi
  have : P.asIdeal.IsPrime := P.isPrime
  have hex : ∃ f ∈ P.asIdeal, f ∉ (prime u hu).asIdeal := by
    by_contra hn
    apply he
    apply le_antisymm _ hlo
    intro f hf
    by_contra h
    exact hn ⟨f, hf, h⟩
  obtain ⟨f, hf, hfu⟩ := hex
  let g := cut u hu f
  have hgmem : g ∈ P.asIdeal := by
    have hfg : f - g ∈ (prime u hu).asIdeal := by
      rw [mem_prime]
      intro a ha
      simp [g, cut_apply, ha]
    simpa using P.asIdeal.sub_mem hf (hlo hfg)
  have hg : g.coeff.support.Nonempty := by
    by_contra hn
    have hs : g.coeff.support = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    apply hfu
    change g ∈ (⊥ : Ideal (AddMonoidAlgebra k M))
    rw [Ideal.mem_bot]
    ext a
    exact Finsupp.notMem_support_iff.mp (by simp [hs])
  have hgu : ∀ b ∈ g.coeff.support, u b = 0 := by
    intro b hb
    by_contra h
    exact (Finsupp.mem_support_iff.mp hb) (by simp [g, cut_apply, h])
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image g.coeff.support v hg
  obtain ⟨t, ht, hdiv⟩ := hshift a (hgu a ha)
  have hex : ∀ b : g.coeff.support, ∃ d, u d = 0 ∧ a + d = b.val + t :=
    fun b => hdiv b (hgu b b.property) (hmin b b.property)
  choose d hdu hd using hex
  let h : AddMonoidAlgebra k M := ∑ b : g.coeff.support, single (d b) (g.coeff b)
  have heq : single a (1 : k) * h = single t 1 * g := by
    conv_rhs => rw [← sum_support g]
    dsimp only [h]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_coe_sort g.coeff.support]
    apply Finset.sum_congr rfl
    intro b _
    simp only [single_mul_single, one_mul, hd b, add_comm b.val t]
  have hh : h ∉ (prime v hv).asIdeal := by
    rw [mem_prime]
    intro hh
    let a' : g.coeff.support := ⟨a, ha⟩
    have hvd : v (d a') = 0 := by
      have hh := congrArg v (hd a')
      simp only [map_add, ht, add_zero, a'] at hh
      linarith
    have hcoeff := hh (d a') hvd
    dsimp [h] at hcoeff
    rw [coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single a'] at hcoeff
    · exact (Finsupp.mem_support_iff.mp ha) (by simpa [a'] using hcoeff)
    · intro b hb hba
      have hdne : d b ≠ d a' := by
        intro he
        apply hba
        apply Subtype.ext
        exact add_right_cancel ((hd b).symm.trans (by rw [he, hd a']))
      simp [coeff_single, hdne, Ne.symm hdne]
    · simp
  have hamem : single a (1 : k) ∈ P.asIdeal := by
    apply (P.isPrime.mem_or_mem ?_).resolve_right (fun h => hh (hhi h))
    rw [heq]
    exact P.asIdeal.mul_mem_left _ hgmem
  have hva : 0 < v a := by
    have ha' := (single_mem_prime v hv a).mp (hhi hamem)
    exact lt_of_le_of_ne (hv a) (Ne.symm ha')
  intro f' hf'
  apply mem_of_support
  intro b hb
  by_cases hub : u b = 0
  · have hvb : 0 < v b := by
      have hvne : v b ≠ 0 :=
        fun he => (Finsupp.mem_support_iff.mp hb) ((mem_prime v hv f').mp hf' b he)
      exact lt_of_le_of_ne (hv b) (Ne.symm hvne)
    obtain ⟨n, hn⟩ := exists_nat_gt (v a / v b)
    have hle : v a ≤ v (n • b) := by
      rw [map_nsmul, nsmul_eq_mul]
      exact le_of_lt ((div_lt_iff₀ hvb).mp hn)
    obtain ⟨e, he⟩ := hdiv (n • b) (by simp [hub]) hle
    apply member_of_shifted_power P.asIdeal a b t e n he.2 _ hamem
    intro h
    exact (single_mem_prime v hv t).mp (hhi h) ht
  · exact hlo ((single_mem_prime u hu b).mpr hub)

end OMA.Mo212537

namespace OMA.Mo212537

open AddMonoidAlgebra

-- The monoid is cut out by three linear inequalities in rational coordinates.
-- The irrational linear form vanishes on precisely the vertical axis of the monoid.
noncomputable def plane : (Fin 3 → ℚ) →+ ℝ where
  toFun a := (a 0 : ℝ) + Real.sqrt 2 * (a 1 : ℝ)
  map_zero' := by simp
  map_add' a b := by
    simp only [Pi.add_apply, Rat.cast_add]
    ring

def mon : AddSubmonoid (Fin 3 → ℚ) where
  carrier := {a | 0 ≤ plane a ∧ 0 ≤ a 2 ∧ 0 ≤ a 0 + a 2}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change 0 ≤ plane (a+b) ∧ 0 ≤ a 2+b 2 ∧ 0 ≤ a 0+b 0+(a 2+b 2)
    change 0 ≤ plane a ∧ 0 ≤ a 2 ∧ 0 ≤ a 0 + a 2 at ha
    change 0 ≤ plane b ∧ 0 ≤ b 2 ∧ 0 ≤ b 0 + b 2 at hb
    exact ⟨by rw [map_add]; exact add_nonneg ha.1 hb.1,
      add_nonneg ha.2.1 hb.2.1, by linarith [ha.2.2, hb.2.2]⟩

noncomputable def w : mon →+ ℝ := plane.comp mon.subtype

noncomputable def z : mon →+ ℝ where
  toFun a := (a.val 2 : ℝ)
  map_zero' := by simp
  map_add' a b := Rat.cast_add _ _

noncomputable def xz : mon →+ ℝ where
  toFun a := ((a.val 0 + a.val 2 : ℚ) : ℝ)
  map_zero' := by simp
  map_add' a b := by
    change (((a.val 0 + b.val 0) + (a.val 2 + b.val 2) : ℚ) : ℝ) = _
    push_cast
    ring

theorem w_nonneg (a : mon) : 0 ≤ w a := a.property.1
theorem z_nonneg (a : mon) : 0 ≤ z a := by
  change (0 : ℝ) ≤ (a.val 2 : ℝ)
  exact_mod_cast a.property.2.1
theorem xz_nonneg (a : mon) : 0 ≤ xz a := by
  change (0 : ℝ) ≤ ((a.val 0 + a.val 2 : ℚ) : ℝ)
  exact_mod_cast a.property.2.2

theorem plane_coords {a : Fin 3 → ℚ} (h : plane a = 0) :
    a 0 = 0 ∧ a 1 = 0 := by
  change (a 0 : ℝ) + Real.sqrt 2 * (a 1 : ℝ) = 0 at h
  have h1 : a 1 = 0 := by
    by_contra hn
    apply irrational_sqrt_two.ne_rat (-a 0 / a 1)
    push_cast
    apply (eq_div_iff (by exact_mod_cast hn)).mpr
    linarith
  exact ⟨by exact_mod_cast (show (a 0 : ℝ) = 0 by simpa [h1] using h), h1⟩

theorem w_shift (a : mon) : ∃ t : mon, w t = 0 ∧
    ∀ b : mon, w a ≤ w b → ∃ d : mon, a + d = b + t := by
  let c : ℚ := a.val 2 + (a.val 0 + a.val 2)
  have hc : 0 ≤ c := add_nonneg a.property.2.1 a.property.2.2
  let t : mon := ⟨![0, 0, c], by
    change 0 ≤ plane ![0, 0, c] ∧ 0 ≤ c ∧ 0 ≤ (0 : ℚ) + c
    simpa [plane] using hc⟩
  have ht : w t = 0 := by simp [w, plane, t]
  refine ⟨t, ht, fun b hb => ⟨⟨b.val + t.val - a.val, ?_⟩, ?_⟩⟩
  · have hcast : plane (b.val + t.val - a.val) = w b + w t - w a := by
      rw [map_sub, map_add]
      rfl
    change 0 ≤ plane (b.val + t.val - a.val) ∧
      0 ≤ b.val 2 + c - a.val 2 ∧
      0 ≤ b.val 0 + 0 - a.val 0 + (b.val 2 + c - a.val 2)
    rw [hcast, ht, add_zero]
    exact ⟨sub_nonneg.mpr hb, by dsimp [c]; linarith [b.property.2.1, a.property.2.2],
      by dsimp [c]; linarith [b.property.2.2, a.property.2.1]⟩
  · apply Subtype.ext
    change a.val + (b.val + t.val - a.val) = b.val + t.val
    abel

theorem z_shift (a : mon) (ha : w a = 0) :
    ∀ b : mon, w b = 0 → (w + z) a ≤ (w + z) b →
      ∃ d : mon, w d = 0 ∧ a + d = b + 0 := by
  intro b hb hle
  obtain ⟨ha0, ha1⟩ := plane_coords ha
  obtain ⟨hb0, hb1⟩ := plane_coords hb
  change a.val 0 = 0 at ha0
  change b.val 0 = 0 at hb0
  have hzle : a.val 2 ≤ b.val 2 := by
    have hh : z a ≤ z b := by simpa [ha, hb] using hle
    change (a.val 2 : ℝ) ≤ (b.val 2 : ℝ) at hh
    exact_mod_cast hh
  have hw : plane (b.val - a.val) = 0 := by
    rw [map_sub]
    change w b - w a = 0
    simp [ha, hb]
  let d : mon := ⟨b.val - a.val, by
    change 0 ≤ plane (b.val - a.val) ∧ 0 ≤ b.val 2 - a.val 2 ∧
      0 ≤ b.val 0 - a.val 0 + (b.val 2 - a.val 2)
    simp [hw, ha0, hb0, sub_nonneg.mpr hzle]⟩
  refine ⟨d, hw, ?_⟩
  apply Subtype.ext
  change a.val + (b.val - a.val) = b.val + 0
  abel

end OMA.Mo212537

namespace OMA.Mo212537

theorem bad_interval {α : Type} [PartialOrder α] {a b c d e : α}
    (hab : a < b) (hbc : b < c) (had : a < d) (hde : d < e) (hec : e < c)
    (hs₁ : ∀ p, a ≤ p → p ≤ b → p = a ∨ p = b)
    (hs₂ : ∀ p, b ≤ p → p ≤ c → p = b ∨ p = c) :
    ¬ ∃ n : ℕ, ∀ chain : Set (Set.Icc a c),
      IsMaxChain (· ≤ ·) chain → chain.encard = n := by
  let a' : Set.Icc a c := ⟨a, le_rfl, (hab.trans hbc).le⟩
  let b' : Set.Icc a c := ⟨b, hab.le, hbc.le⟩
  let c' : Set.Icc a c := ⟨c, (hab.trans hbc).le, le_rfl⟩
  let d' : Set.Icc a c := ⟨d, had.le, (hde.trans hec).le⟩
  let e' : Set.Icc a c := ⟨e, (had.trans hde).le, hec.le⟩
  have ab : a' < b' := hab
  have bc : b' < c' := hbc
  have ad : a' < d' := had
  have de : d' < e' := hde
  have ec : e' < c' := hec
  have ac : a' < c' := ab.trans bc
  have ae : a' < e' := ad.trans de
  have dc : d' < c' := de.trans ec
  let s : Set (Set.Icc a c) := {a', b', c'}
  let t : Set (Set.Icc a c) := {a', d', e', c'}
  have hs : IsMaxChain (· ≤ ·) s := by
    refine ⟨?_, ?_⟩
    · intro p hp q hq hne
      simp only [s, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
        first
        | exact (hne rfl).elim
        | apply Or.inl; exact (lt_of_lt_of_le (by assumption) le_rfl).le
        | apply Or.inr; exact (lt_of_lt_of_le (by assumption) le_rfl).le
    · intro T hT hsub
      apply Set.Subset.antisymm hsub
      intro p hp
      by_cases hpb : p = b'
      · simp [s, hpb]
      have hbt : b' ∈ T := hsub (by simp [s])
      rcases hT hp hbt hpb with h | h
      · rcases hs₁ p p.property.1 h with h | h <;>
          first
          | have hh : p = a' := Subtype.ext h
            simp [s, hh]
          | have hh : p = b' := Subtype.ext h
            simp [s, hh]
      · rcases hs₂ p h p.property.2 with h | h <;>
          first
          | have hh : p = b' := Subtype.ext h
            simp [s, hh]
          | have hh : p = c' := Subtype.ext h
            simp [s, hh]
  have ht : IsChain (· ≤ ·) t := by
    intro p hp q hq hne
    simp only [t, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
      first
        | exact (hne rfl).elim
        | apply Or.inl; exact (lt_of_lt_of_le (by assumption) le_rfl).le
        | apply Or.inr; exact (lt_of_lt_of_le (by assumption) le_rfl).le
  obtain ⟨T, hm, hsub⟩ := ht.exists_maxChain
  have hsc : s.encard = 3 := by
    change ({a', b', c'} : Set (Set.Icc a c)).encard = 3
    rw [Set.encard_insert_of_notMem, Set.encard_pair bc.ne]
    · norm_num
    · simp [ab.ne, ac.ne]
  have htc : t.encard = 4 := by
    change ({a', d', e', c'} : Set (Set.Icc a c)).encard = 4
    rw [Set.encard_insert_of_notMem, Set.encard_insert_of_notMem, Set.encard_pair ec.ne]
    · norm_num
    · simp [de.ne, dc.ne]
    · simp [ad.ne, ae.ne, ac.ne]
  rintro ⟨n, hn⟩
  have hle := Set.encard_le_encard hsub
  rw [htc, hn T hm, ← hn s hs, hsc] at hle
  norm_num at hle

end OMA.Mo212537

namespace OMA.Mo212537

open AddMonoidAlgebra
open OMA.S_mo_212537

noncomputable def aX : mon := ⟨![1, 0, 0], by
  change 0 ≤ plane ![1, 0, 0] ∧ 0 ≤ (0 : ℚ) ∧ 0 ≤ (1 : ℚ) + 0
  norm_num [plane]⟩

noncomputable def aY : mon := ⟨![0, 1, 0], by
  change 0 ≤ plane ![0, 1, 0] ∧ 0 ≤ (0 : ℚ) ∧ 0 ≤ (0 : ℚ) + 0
  simpa [plane] using Real.sqrt_nonneg (2 : ℝ)⟩

noncomputable def aZ : mon := ⟨![0, 0, 1], by
  change 0 ≤ plane ![0, 0, 1] ∧ 0 ≤ (1 : ℚ) ∧ 0 ≤ (0 : ℚ) + 1
  norm_num [plane]⟩

theorem prime_lt {k M : Type} [Field k] [AddCommMonoid M] [IsDomain (AddMonoidAlgebra k M)]
    {u v : M →+ ℝ} {hu : ∀ a, 0 ≤ u a} {hv : ∀ a, 0 ≤ v a}
    (h : ∀ a, v a = 0 → u a = 0) (a : M) (ha : u a = 0) (hb : v a ≠ 0) :
    (prime u hu : PrimeSpectrum (AddMonoidAlgebra k M)) < prime v hv := by
  refine lt_of_le_of_ne (prime_le h) ?_
  intro eq
  have hle := eq.ge
  exact (single_mem_prime u hu a).mp (hle ((single_mem_prime v hv a).mpr hb)) ha

theorem noncatenary (k : Type) [Field k] [IsDomain (AddMonoidAlgebra k mon)] :
    ¬ IsCatenary (AddMonoidAlgebra k mon) := by
  have h0 (a : mon) : 0 ≤ (0 : mon →+ ℝ) a := le_rfl
  have htop (a : mon) : 0 ≤ (w + z) a := add_nonneg (w_nonneg a) (z_nonneg a)
  have he (a : mon) : 0 ≤ (z + xz) a := add_nonneg (z_nonneg a) (xz_nonneg a)
  have hw (a : mon) : (w + z) a = 0 → w a = 0 := by
    change w a + z a = 0 → _
    intro h
    linarith [w_nonneg a, z_nonneg a]
  have hze (a : mon) : (z + xz) a = 0 → z a = 0 := by
    change z a + xz a = 0 → _
    intro h
    linarith [z_nonneg a, xz_nonneg a]
  have htop_e (a : mon) : (w + z) a = 0 → (z + xz) a = 0 := by
    intro h
    have hh : z a = 0 := by
      change w a + z a = 0 at h
      linarith [w_nonneg a, z_nonneg a]
    have ha2 : a.val 2 = 0 := by
      change (a.val 2 : ℝ) = 0 at hh
      exact_mod_cast hh
    have ha0 : a.val 0 = 0 := (plane_coords (hw a h)).1
    change (a.val 2 : ℝ) + ((a.val 0 + a.val 2 : ℚ) : ℝ) = 0
    simp [ha0, ha2]
  let a : PrimeSpectrum (AddMonoidAlgebra k mon) := prime 0 h0
  let b : PrimeSpectrum (AddMonoidAlgebra k mon) := prime w w_nonneg
  let c : PrimeSpectrum (AddMonoidAlgebra k mon) := prime (w + z) htop
  let d : PrimeSpectrum (AddMonoidAlgebra k mon) := prime z z_nonneg
  let e : PrimeSpectrum (AddMonoidAlgebra k mon) := prime (z + xz) he
  have hzZ : z aZ = 1 := by change ((1 : ℚ) : ℝ) = 1; norm_num
  have hwZ : w aZ = 0 := by norm_num [w, plane, aZ]
  have hzX : z aX = 0 := by change ((0 : ℚ) : ℝ) = 0; norm_num
  have hxzX : xz aX = 1 := by change (((1 + 0 : ℚ)) : ℝ) = 1; norm_num
  have hzY : z aY = 0 := by change ((0 : ℚ) : ℝ) = 0; norm_num
  have hxzY : xz aY = 0 := by change (((0 + 0 : ℚ)) : ℝ) = 0; norm_num
  have hab : a < b := prime_lt (fun _ _ => rfl) aX rfl (by norm_num [w, plane, aX])
  have hbc : b < c := prime_lt hw aZ hwZ (by simp [hwZ, hzZ])
  have had : a < d := prime_lt (fun _ _ => rfl) aZ rfl (by simp [hzZ])
  have hde : d < e := prime_lt hze aX hzX (by simp [hzX, hxzX])
  have hec : e < c := prime_lt htop_e aY (by simp [hzY, hxzY]) (by
    change w aY + z aY ≠ 0
    rw [hzY, add_zero]
    simpa [w, plane, aY] using ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)))
  intro hc
  apply bad_interval hab hbc had hde hec _ _ (hc a c (hab.trans hbc).le)
  · apply saturated
    intro a _
    obtain ⟨t, ht, h⟩ := w_shift a
    exact ⟨t, ht, fun b _ hb => let ⟨d, hd⟩ := h b hb; ⟨d, rfl, hd⟩⟩
  · apply saturated
    intro a ha
    exact ⟨0, map_zero _, z_shift a ha⟩

end OMA.Mo212537


namespace OMA.Mo212537

theorem domainMon (k : Type) [Field k] : IsDomain (AddMonoidAlgebra k mon) := by
  let f : mon →+ Lex (Fin 3 → ℚ) :=
    { toFun := fun a => toLex a.val
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact Function.Injective.isDomain (AddMonoidAlgebra.mapDomainRingHom k f)
    (AddMonoidAlgebra.mapDomain_injective (toLex.injective.comp Subtype.val_injective))

end OMA.Mo212537

namespace OMA.Mo212537

open MvPolynomial

noncomputable def rank (k A : Type) [Field k] [CommRing A] [Algebra k A] : ℕ :=
  (Algebra.trdeg k A).toNat

theorem trdeg_integral {k B A : Type} [Field k] [CommRing B] [IsDomain B]
    [CommRing A] [IsDomain A] [Algebra k B] [Algebra k A]
    (f : B →ₐ[k] A) (hf : Function.Injective f) (hi : f.IsIntegral) :
    Algebra.trdeg k A = Algebra.trdeg k B := by
  letI : Algebra B A := f.toRingHom.toAlgebra
  letI : IsScalarTower k B A := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  letI : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).mpr hf
  letI : Algebra.IsIntegral B A := ⟨hi⟩
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k B
  have h := hs.algebraMap_comp (A := A)
  exact h.cardinalMk_eq_trdeg.symm.trans hs.cardinalMk_eq_trdeg

theorem normalized_rank {k A : Type} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] {n : ℕ} (f : MvPolynomial (Fin n) k →ₐ[k] A)
    (hf : Function.Injective f) (hi : f.IsIntegral) :
    Algebra.trdeg k A = n := by
  rw [trdeg_integral f hf hi, ← (IsTranscendenceBasis.mvPolynomial (Fin n) k).cardinalMk_eq_trdeg]
  simp

theorem rank_cast (k A : Type) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] :
    Algebra.trdeg k A = (rank k A : Cardinal) := by
  obtain ⟨n, f, hf, hi⟩ := exists_integral_inj_algHom_of_fg k A
  have h := normalized_rank f hf hi
  simp [rank, h]

theorem rank_quotient_lt {k A : Type} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (P : Ideal A) [P.IsPrime] (hP : P ≠ ⊥) :
    rank k (A ⧸ P) < rank k A := by
  classical
  by_contra hn
  let π := Ideal.Quotient.mkₐ k P
  obtain ⟨n, f, hf, hi⟩ := exists_integral_inj_algHom_of_fg k (A ⧸ P)
  have he := normalized_rank f hf hi
  have hn' : Algebra.trdeg k A ≤ Cardinal.mk (Fin n) := by
    have hh : rank k A ≤ n := by simpa [rank, he] using (not_lt.mp hn)
    rw [rank_cast k A]
    simpa using hh
  have honto : Function.Surjective π := Ideal.Quotient.mk_surjective
  let x (i : Fin n) : A := (honto (f (X i))).choose
  have hx (i : Fin n) : π (x i) = f (X i) := (honto (f (X i))).choose_spec
  have hcomp : π.comp (aeval x) = f := by
    ext i
    simpa [hx]
  have hinj : Function.Injective (aeval x) := Function.Injective.of_comp (by
    change Function.Injective (π.comp (aeval x))
    rw [hcomp]
    exact hf)
  have hb : IsTranscendenceBasis k x :=
    (show AlgebraicIndependent k x from hinj).isTranscendenceBasis_of_trdeg_le_of_finite hn'
  let B := Algebra.adjoin k (Set.range x)
  letI : Algebra.IsAlgebraic B A := hb.isAlgebraic
  have hem : Ideal.comap (algebraMap B A) P = ⊥ := by
    apply le_antisymm _ bot_le
    intro b hb'
    rw [Ideal.mem_bot]
    apply Subtype.ext
    change b.val = 0
    have hm : b.val ∈ (aeval x : MvPolynomial (Fin n) k →ₐ[k] A).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval k x]
      exact b.property
    obtain ⟨p, hp⟩ := hm
    change (aeval x : MvPolynomial (Fin n) k →ₐ[k] A) p = b.val at hp
    have hbP : b.val ∈ P := hb'
    have hπ : π b.val = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hbP
    have hfp : f p = 0 := by
      rw [← hcomp]
      change π (aeval x p) = 0
      rw [hp, hπ]
    have hp0 : p = 0 := hf (hfp.trans (map_zero f).symm)
    rw [← hp, hp0, map_zero]
  apply hP
  apply le_antisymm _ bot_le
  intro a ha
  rw [Ideal.mem_bot]
  by_contra hn
  obtain ⟨r, hr, hdiv⟩ := (show IsAlgebraic B a from Algebra.IsAlgebraic.isAlgebraic a).exists_nonzero_dvd (mem_nonZeroDivisors_iff_ne_zero.mpr hn)
  have hm := P.mem_of_dvd hdiv ha
  have hmem : r ∈ Ideal.comap (algebraMap B A) P := hm
  rw [hem, Ideal.mem_bot] at hmem
  exact hr hmem

end OMA.Mo212537

namespace OMA.Mo212537

open MvPolynomial

theorem poly_quotient_lower {k : Type} [Field k] {n : ℕ} {g : MvPolynomial (Fin n) k}
    (hg : Prime g) :
    n - 1 ≤ rank k ((MvPolynomial (Fin n) k) ⧸ Ideal.span {g}) := by
  classical
  let Q : Ideal (MvPolynomial (Fin n) k) := Ideal.span {g}
  letI : Q.IsPrime := (Ideal.span_singleton_prime hg.ne_zero).mpr hg
  have hex : ∃ j, j ∈ g.vars := by
    by_contra h
    have hg' := MvPolynomial.vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp h)
    have hc : MvPolynomial.coeff 0 g ≠ 0 := by
      intro hz
      exact hg.ne_zero (by simpa [hz] using hg')
    apply hg.not_isUnit
    rw [hg']
    exact (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C
  obtain ⟨j, hj⟩ := hex
  let J := {i : Fin n // i ≠ j}
  let f : MvPolynomial J k →ₐ[k] (MvPolynomial (Fin n) k ⧸ Q) :=
    (Ideal.Quotient.mkₐ k Q).comp (rename Subtype.val)
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro p hp
    by_contra hn
    have hn' : rename (R := k) (fun i : J => i.val) p ≠ 0 := fun h =>
      hn (rename_injective _ Subtype.val_injective (h.trans (map_zero _).symm))
    have hm : rename (R := k) (fun i : J => i.val) p ∈ Q :=
      Ideal.Quotient.eq_zero_iff_mem.mp hp
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hm
    have hq0 : q ≠ 0 := by
      intro hz
      apply hn'
      simp [hq, hz]
    have hdeg : degreeOf j (rename (R := k) (fun i : J => i.val) p) = 0 := by
      by_contra h
      obtain ⟨i, _, hi⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr h)
      exact i.property hi
    have hh := mem_vars_iff_degreeOf_ne_zero.mp hj
    rw [hq, degreeOf_mul_eq hg.ne_zero hq0] at hdeg
    omega
  have hi := ((algebraicIndependent_X J k).map hf.injOn).cardinalMk_le_trdeg
  rw [rank_cast k _] at hi
  simpa [Cardinal.mk_fintype, J, Fintype.card_subtype_compl (fun i : Fin n => i = j),
    Fintype.card_subtype_eq] using hi

theorem adjacent_rank {k A : Type} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (P : Ideal A) [P.IsPrime] (hp : P ≠ ⊥)
    (hmin : ∀ I : Ideal A, I.IsPrime → I < P → I = ⊥) :
    rank k A = rank k (A ⧸ P) + 1 := by
  classical
  obtain ⟨n, f, hf, hi⟩ := exists_integral_inj_algHom_of_fg k A
  let B := MvPolynomial (Fin n) k
  letI : Algebra B A := f.toRingHom.toAlgebra
  letI : IsScalarTower k B A := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  letI : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).mpr hf
  letI : Algebra.IsIntegral B A := ⟨hi⟩
  let Q := Ideal.comap (algebraMap B A) P
  letI : Q.IsPrime := Ideal.comap_isPrime _ _
  letI : P.LiesOver Q := ⟨rfl⟩
  have hQ : Q ≠ ⊥ := fun h => hp (Ideal.IsIntegral.eq_bot_of_comap_eq_bot B h)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ
  obtain ⟨s, hs, hprod⟩ := UniqueFactorizationMonoid.exists_prime_factors x hx0
  have hm : s.prod ∈ Q := Q.mem_of_dvd hprod.symm.dvd hx
  have exists_factor (t : Multiset B) : t.prod ∈ Q → ∃ g ∈ t, g ∈ Q := by
    induction t using Multiset.induction_on with
    | empty =>
      intro hh
      have h1 : (1 : B) ∈ Q := by simpa using hh
      apply ((show Q.IsPrime from inferInstance).ne_top ?_).elim
      apply top_unique
      intro b _
      simpa using Q.mul_mem_left b h1
    | cons a t ih =>
      rw [Multiset.prod_cons]
      intro hh
      rcases (show Q.IsPrime from inferInstance).mem_or_mem hh with ha | ht
      · exact ⟨a, Multiset.mem_cons_self _ _, ha⟩
      · obtain ⟨b, hb, hbQ⟩ := ih ht
        exact ⟨b, Multiset.mem_cons_of_mem hb, hbQ⟩
  obtain ⟨g, hg, hgQ⟩ := exists_factor s hm
  have hgp := hs g hg
  let J : Ideal B := Ideal.span {g}
  letI : J.IsPrime := (Ideal.span_singleton_prime hgp.ne_zero).mpr hgp
  have hJ : J = Q := by
    have hle : J ≤ Q := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hgQ)
    by_contra hn
    have hlt : J < Q := lt_of_le_of_ne hle hn
    obtain ⟨I, hIP, hI, hIJ⟩ := Ideal.exists_ideal_lt_liesOver_of_lt P hlt
    have hi0 := hmin I hI hIP
    letI : I.LiesOver J := hIJ
    have hij : J = Ideal.comap (algebraMap B A) I := Ideal.LiesOver.over
    have he : J = ⊥ := by
      rw [hij, hi0]
      apply le_antisymm _ bot_le
      intro b hb
      rw [Ideal.mem_bot]
      change f b ∈ (⊥ : Ideal A) at hb
      exact hf ((Ideal.mem_bot.mp hb).trans (map_zero f).symm)
    have hh : g ∈ J := Ideal.subset_span (Set.mem_singleton g)
    rw [he, Ideal.mem_bot] at hh
    exact hgp.ne_zero hh
  have hnorm : rank k A = n := by simp [rank, normalized_rank f hf hi]
  have hstrict := rank_quotient_lt P hp (k := k)
  rw [hnorm] at hstrict ⊢
  let F : B ⧸ Q →ₐ[k] A ⧸ P := Ideal.quotientMapₐ P f le_rfl
  have hF : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk P (f b) = 0 at hx
    have hb : f b ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (show b ∈ Q from hb)
  have hFI : F.IsIntegral := RingHom.IsIntegral.quotient f.toRingHom hi
  have hsame : rank k (A ⧸ P) = rank k (B ⧸ Q) :=
    congrArg Cardinal.toNat (trdeg_integral F hF hFI)
  have hlower : n - 1 ≤ rank k (A ⧸ P) := by
    rw [hsame, ← hJ]
    exact poly_quotient_lower hgp
  omega

end OMA.Mo212537

namespace OMA.Mo212537

theorem ranked_catenary {α : Type} [PartialOrder α] (d : α → ℕ)
    (hstrict : StrictAnti d)
    (hstep : ∀ a b, a < b → (¬ ∃ x, a < x ∧ x < b) → d a = d b + 1)
    (p q : α) (hpq : p ≤ q) :
    ∃ n : ℕ, ∀ c : Set (Set.Icc p q), IsMaxChain (· ≤ ·) c → c.encard = n := by
  classical
  let r (x : Set.Icc p q) := d x.val
  let D := Set.Icc (d q) (d p)
  refine ⟨D.ncard, ?_⟩
  intro c hc
  have cmp (a b : Set.Icc p q) (ha : a ∈ c) (hb : b ∈ c) : a ≤ b ∨ b ≤ a := by
    by_cases h : a = b
    · exact Or.inl h.le
    · exact hc.1 ha hb h
  have fromRank (a b : Set.Icc p q) (ha : a ∈ c) (hb : b ∈ c) (h : r b ≤ r a) : a ≤ b := by
    rcases cmp a b ha hb with hab | hba
    · exact hab
    · by_contra hn
      exact (not_lt_of_ge h) (hstrict (show b.val < a.val from lt_of_le_of_ne hba (fun e => hn e.ge)))
  have mem (a : Set.Icc p q) (h : ∀ b ∈ c, a ≤ b ∨ b ≤ a) : a ∈ c := by
    have hh : IsChain (· ≤ ·) (insert a c) := by
      intro b hb e he hne
      rcases Set.mem_insert_iff.mp hb with hba | hb'
      · subst b
        rcases Set.mem_insert_iff.mp he with hea | he'
        · subst e
          exact (hne rfl).elim
        · exact h _ he'
      · rcases Set.mem_insert_iff.mp he with hea | he'
        · subst e
          exact (h _ hb').symm
        · exact hc.1 hb' he' hne
    rw [hc.2 hh (Set.subset_insert _ _)]
    exact Set.mem_insert _ _
  let p' : Set.Icc p q := ⟨p, le_rfl, hpq⟩
  let q' : Set.Icc p q := ⟨q, hpq, le_rfl⟩
  have hp : p' ∈ c := mem p' (fun b _ => Or.inl b.property.1)
  have hq : q' ∈ c := mem q' (fun b _ => Or.inr b.property.2)
  have bounds (x : Set.Icc p q) : r x ∈ D :=
    ⟨hstrict.antitone x.property.2, hstrict.antitone x.property.1⟩
  let F : c → D := fun x => ⟨r x.val, bounds x.val⟩
  have hinj : Function.Injective F := by
    intro a b h
    have hh : r a.val = r b.val := congrArg Subtype.val h
    exact Subtype.ext (le_antisymm (fromRank _ _ a.property b.property hh.ge)
      (fromRank _ _ b.property a.property hh.le))
  have hD : D.Finite := Set.finite_Icc _ _
  letI : Finite D := hD.to_subtype
  letI : Finite c := Finite.of_injective F hinj
  have hcf : c.Finite := Set.toFinite c
  have hsurj : Function.Surjective F := by
    intro m
    by_contra hn
    have avoids (x : Set.Icc p q) (hx : x ∈ c) : r x ≠ m.val :=
      fun h => hn ⟨⟨x, hx⟩, Subtype.ext h⟩
    let A := hcf.toFinset.filter fun x => m.val < r x
    let B := hcf.toFinset.filter fun x => r x < m.val
    have hA : A.Nonempty := by
      refine ⟨p', Finset.mem_filter.mpr ⟨hcf.mem_toFinset.mpr hp, ?_⟩⟩
      exact lt_of_le_of_ne m.property.2 (Ne.symm (avoids p' hp))
    have hB : B.Nonempty := by
      refine ⟨q', Finset.mem_filter.mpr ⟨hcf.mem_toFinset.mpr hq, ?_⟩⟩
      exact lt_of_le_of_ne m.property.1 (avoids q' hq)
    obtain ⟨a, ha, hamin⟩ := Finset.exists_min_image A r hA
    obtain ⟨b, hb, hbmax⟩ := Finset.exists_max_image B r hB
    obtain ⟨hac, hai⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbc, hbi⟩ := Finset.mem_filter.mp hb
    replace hac := hcf.mem_toFinset.mp hac
    replace hbc := hcf.mem_toFinset.mp hbc
    have hab : a < b := lt_of_le_of_ne (fromRank a b hac hbc (by omega)) (by
      intro h
      rw [h] at hai
      omega)
    have hmid : ∃ x : α, a.val < x ∧ x < b.val := by
      by_contra hh
      have hh' := hstep a.val b.val hab hh
      change r a = r b + 1 at hh'
      omega
    obtain ⟨x, hax, hxb⟩ := hmid
    let x' : Set.Icc p q := ⟨x, a.property.1.trans hax.le, hxb.le.trans b.property.2⟩
    have hax' : a < x' := hax
    have hxb' : x' < b := hxb
    have position (y : Set.Icc p q) (hy : y ∈ c) : y ≤ a ∨ b ≤ y := by
      rcases lt_or_gt_of_ne (avoids y hy) with h | h
      · exact Or.inr (fromRank b y hbc hy (hbmax y (Finset.mem_filter.mpr
          ⟨hcf.mem_toFinset.mpr hy, h⟩)))
      · exact Or.inl (fromRank y a hy hac (hamin y (Finset.mem_filter.mpr
          ⟨hcf.mem_toFinset.mpr hy, h⟩)))
    have hx : x' ∈ c := mem x' (by
      intro y hy
      rcases position y hy with h | h
      · exact Or.inr (h.trans hax'.le)
      · exact Or.inl (hxb'.le.trans h))
    rcases position x' hx with h | h
    · exact (not_lt_of_ge h) hax'
    · exact (not_lt_of_ge h) hxb'
  rw [Set.encard_congr (Equiv.ofBijective F ⟨hinj, hsurj⟩)]
  exact (ENat.coe_toNat (Set.encard_ne_top_iff.mpr hD)).symm

end OMA.Mo212537

namespace OMA.Mo212537

open OMA.S_mo_212537

theorem affine_pair (k A : Type) [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] {p q : PrimeSpectrum A} (hpq : p < q) :
    rank k (A ⧸ q.asIdeal) < rank k (A ⧸ p.asIdeal) ∧
      ((¬ ∃ x, p < x ∧ x < q) →
        rank k (A ⧸ p.asIdeal) = rank k (A ⧸ q.asIdeal) + 1) := by
  have : p.asIdeal.IsPrime := p.isPrime
  have : q.asIdeal.IsPrime := q.isPrime
  let π := Ideal.Quotient.mk p.asIdeal
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  let Q : Ideal (A ⧸ p.asIdeal) := Ideal.map π q.asIdeal
  have hbot : Ideal.comap π (⊥ : Ideal (A ⧸ p.asIdeal)) = p.asIdeal := by
    ext x
    change π x ∈ (⊥ : Ideal (A ⧸ p.asIdeal)) ↔ x ∈ p.asIdeal
    rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
  have hcomap : Ideal.comap π Q = q.asIdeal := by
    rw [Ideal.comap_map_of_surjective _ hπ, hbot, sup_eq_left.mpr hpq.le]
  have hne : Q ≠ ⊥ := by
    intro he
    rw [he, hbot] at hcomap
    exact hpq.ne (PrimeSpectrum.ext hcomap)
  have hinj := Ideal.comap_injective_of_surjective π hπ
  have : Q.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hpq.le
  let e : ((A ⧸ p.asIdeal) ⧸ Q) ≃ₐ[k] (A ⧸ q.asIdeal) :=
    DoubleQuot.quotQuotEquivQuotOfLEₐ k hpq.le
  have hfi : e.toAlgHom.IsIntegral :=
    RingHom.isIntegral_of_surjective e.toAlgHom.toRingHom e.surjective
  have he : rank k (A ⧸ q.asIdeal) = rank k ((A ⧸ p.asIdeal) ⧸ Q) :=
    congrArg Cardinal.toNat (trdeg_integral e.toAlgHom e.injective hfi)
  rw [he]
  refine ⟨rank_quotient_lt Q hne, ?_⟩
  intro hmin
  apply adjacent_rank Q hne
  intro I hI hlt
  by_contra hn
  have : I.IsPrime := hI
  let x : PrimeSpectrum A := ⟨Ideal.comap π I, Ideal.comap_isPrime π I⟩
  apply hmin
  refine ⟨x, ?_, ?_⟩
  · change p.asIdeal < Ideal.comap π I
    calc
      p.asIdeal = Ideal.comap π (⊥ : Ideal (A ⧸ p.asIdeal)) := hbot.symm
      _ < Ideal.comap π I :=
        lt_of_le_of_ne (Ideal.comap_mono bot_le) (fun h => hn (hinj h).symm)
  · change Ideal.comap π I < q.asIdeal
    rw [← hcomap]
    exact lt_of_le_of_ne (Ideal.comap_mono hlt.le) (fun h => hlt.ne (hinj h))

theorem affine_catenary (k A : Type) [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] : IsCatenary A := by
  apply ranked_catenary (fun p : PrimeSpectrum A => rank k (A ⧸ p.asIdeal))
  · intro p q hpq
    exact (affine_pair k A hpq).1
  · intro p q hpq
    exact (affine_pair k A hpq).2

end OMA.Mo212537

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212537.main) := by
  intro h
  have hc : OMA.S_mo_212537.IsUniversallyCatenary ℚ := by
    refine ⟨inferInstance, ?_⟩
    intro A _ _ hA
    have := hA
    exact OMA.Mo212537.affine_catenary ℚ A
  have := OMA.Mo212537.domainMon ℚ
  exact OMA.Mo212537.noncatenary ℚ (h ℚ hc 3 OMA.Mo212537.mon)
