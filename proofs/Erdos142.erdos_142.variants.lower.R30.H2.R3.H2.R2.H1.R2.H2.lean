import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H1_R2
import Mathlib

open Finset
open scoped Pointwise

namespace RuzsaScratch

def castSet (S : Finset ℕ) : Finset ℤ :=
  S.image (fun x : ℕ => (x : ℤ))

def diffSet (S : Finset ℕ) : Finset ℤ :=
  ((castSet S + castSet S) - (castSet S + castSet S)).erase 0

lemma ruzsa_model_core (S : Finset ℕ) (hS : S.Nonempty) (m : ℕ)
    (hm : 2 * (diffSet S).card < m) :
    ∃ (S' : Finset ℕ) (ψ : ℕ → ZMod m),
      S' ⊆ S ∧ S.card ≤ 2 * S'.card ∧
      ∀ a ∈ S', ∀ b ∈ S', ∀ c ∈ S', ∀ d ∈ S',
        a + b = c + d ↔ ψ a + ψ b = ψ c + ψ d := by
  classical
  have hmpos : 0 < m := by omega
  haveI : NeZero m := ⟨Nat.ne_of_gt hmpos⟩
  let M0 : ℕ := S.sup id
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (4 * M0 + 4)
  have hqpos : 0 < q := hq_prime.pos
  haveI : Fact (Nat.Prime q) := ⟨hq_prime⟩
  have hq_ge3 : 3 ≤ q := by
    have h1 : 4 * M0 + 4 ≤ q := hq_ge
    omega
  have hq_odd : Odd q := hq_prime.odd_of_ne_two (by omega)
  have hM0 : ∀ a ∈ S, a ≤ M0 := fun a ha => Finset.le_sup (f := id) ha
  have ha_lt_q : ∀ a ∈ S, a < q := by
    intro a ha
    have := hM0 a ha
    omega
  let D : Finset ℤ := diffSet S
  have hmD : 2 * D.card < m := by simpa [D] using hm
  have hD_le : D.card ≤ (castSet S + castSet S - (castSet S + castSet S)).card := by
    exact Finset.card_erase_le
  have hd_ne_zero : ∀ d ∈ D, (d : ZMod q) ≠ 0 := by
    intro d hd hzero
    obtain ⟨hd0, hd_mem⟩ := Finset.mem_erase.mp hd
    rw [Finset.mem_sub] at hd_mem
    obtain ⟨u, hu, v, hv, rfl⟩ := hd_mem
    rw [Finset.mem_add] at hu hv
    obtain ⟨aZ, haZ, bZ, hbZ, rfl⟩ := hu
    obtain ⟨cZ, hcZ, eZ, heZ, rfl⟩ := hv
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp haZ
    obtain ⟨b, hbS, rfl⟩ := Finset.mem_image.mp hbZ
    obtain ⟨c, hcS, rfl⟩ := Finset.mem_image.mp hcZ
    obtain ⟨e, heS, rfl⟩ := Finset.mem_image.mp heZ
    have haM : (a : ℤ) ≤ (M0 : ℤ) := by exact_mod_cast hM0 a haS
    have hbM : (b : ℤ) ≤ (M0 : ℤ) := by exact_mod_cast hM0 b hbS
    have hcM : (c : ℤ) ≤ (M0 : ℤ) := by exact_mod_cast hM0 c hcS
    have heM : (e : ℤ) ≤ (M0 : ℤ) := by exact_mod_cast hM0 e heS
    have hq' : (4 * M0 + 4 : ℕ) ≤ q := hq_ge
    have hq'' : (4 * (M0 : ℤ) + 4) ≤ (q : ℤ) := by exact_mod_cast hq'
    have habs : |((a : ℤ) + (b : ℤ) - ((c : ℤ) + (e : ℤ)))| < (q : ℤ) := by
      rw [abs_lt]
      constructor <;> omega
    have hdvd : (q : ℤ) ∣ ((a : ℤ) + (b : ℤ) - ((c : ℤ) + (e : ℤ))) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
    have hnatdvd : q ∣ (((a : ℤ) + (b : ℤ) - ((c : ℤ) + (e : ℤ))).natAbs) :=
      Int.natCast_dvd.mp hdvd
    have hpos : 0 < (((a : ℤ) + (b : ℤ) - ((c : ℤ) + (e : ℤ))).natAbs) := by
      rw [Int.natAbs_pos]
      intro h0
      apply hd0
      exact h0
    have hle : q ≤ (((a : ℤ) + (b : ℤ) - ((c : ℤ) + (e : ℤ))).natAbs) :=
      Nat.le_of_dvd hpos hnatdvd
    have hcast : ((((a : ℤ) + (b : ℤ) - ((c : ℤ) + (e : ℤ))).natAbs : ℕ) : ℤ) =
        |((a : ℤ) + (b : ℤ) - ((c : ℤ) + (e : ℤ)))| := Int.natCast_natAbs _
    omega
  let U : Finset (ZMod q) := Finset.univ.erase 0
  have hU_card : U.card = q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  let bad (d : ℤ) : Finset (ZMod q) :=
    U.filter fun r => m ∣ (r * (d : ZMod q)).val ∨ m ∣ (q - (r * (d : ZMod q)).val)
  have hbad_card : ∀ d ∈ D, (bad d).card ≤ 2 * ((q - 1) / m) := by
    intro d hd
    have hdz : (d : ZMod q) ≠ 0 := hd_ne_zero d hd
    let T : Finset (ZMod q) := U.filter fun t => m ∣ t.val ∨ m ∣ (q - t.val)
    have hcard_eq : (bad d).card = T.card := by
      refine Finset.card_bij (fun r _ => r * (d : ZMod q)) ?_ ?_ ?_
      · intro r hr
        obtain ⟨hrU, hrP⟩ := Finset.mem_filter.mp hr
        have hr0 : r ≠ 0 := (Finset.mem_erase.mp hrU).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨mul_ne_zero hr0 hdz, Finset.mem_univ _⟩, hrP⟩
      · intro r1 _ r2 _ h
        exact mul_right_cancel₀ hdz h
      · intro t ht
        obtain ⟨htU, htP⟩ := Finset.mem_filter.mp ht
        have ht0 : t ≠ 0 := (Finset.mem_erase.mp htU).1
        refine ⟨t * (d : ZMod q)⁻¹, ?_, by simp [hdz]⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨mul_ne_zero ht0 (inv_ne_zero hdz), Finset.mem_univ _⟩, ?_⟩
        simpa [hdz] using htP
    rw [hcard_eq]
    let T1 : Finset (ZMod q) := U.filter fun t => m ∣ t.val
    let T2 : Finset (ZMod q) := U.filter fun t => m ∣ (q - t.val)
    have hsub : T ⊆ T1 ∪ T2 := by
      intro t ht
      obtain ⟨htU, h1 | h2⟩ := Finset.mem_filter.mp ht
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htU, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htU, h2⟩)
    have hT1 : T1.card ≤ (q - 1) / m := by
      have hinj : T1.card ≤ (Finset.Icc 1 ((q - 1) / m)).card := by
        refine Finset.card_le_card_of_injOn (fun t : ZMod q => t.val / m) ?_ ?_
        · intro t ht
          obtain ⟨htU, hmdvd⟩ := Finset.mem_filter.mp ht
          have ht0 : t ≠ 0 := (Finset.mem_erase.mp htU).1
          have hval_pos : 0 < t.val := Nat.pos_of_ne_zero fun h =>
            ht0 ((ZMod.val_eq_zero t).mp h)
          have hval_le : t.val ≤ q - 1 := Nat.le_sub_one_of_lt (ZMod.val_lt t)
          obtain ⟨k, hk⟩ := hmdvd
          have hk1 : 1 ≤ k := by
            rcases Nat.eq_zero_or_pos k with rfl | hkp
            · rw [mul_zero] at hk; omega
            · exact hkp
          have hdiv : t.val / m = k := by rw [hk, Nat.mul_div_cancel_left k hmpos]
          rw [Finset.mem_coe, Finset.mem_Icc]
          dsimp only
          rw [hdiv]
          exact ⟨hk1, by rw [← hdiv]; exact Nat.div_le_div_right hval_le⟩
        · intro t1 ht1 t2 ht2 heq
          dsimp only at heq
          obtain ⟨_, hmdvd1⟩ := Finset.mem_filter.mp ht1
          obtain ⟨_, hmdvd2⟩ := Finset.mem_filter.mp ht2
          have hv : t1.val = t2.val := by
            rw [← Nat.mul_div_cancel' hmdvd1, ← Nat.mul_div_cancel' hmdvd2, heq]
          exact ZMod.val_injective q hv
      simpa using hinj
    have hT2 : T2.card ≤ (q - 1) / m := by
      have hbij : T2.card = T1.card := by
        refine Finset.card_bij (fun t _ => -t) ?_ ?_ ?_
        · intro t ht
          obtain ⟨htU, hmdvd⟩ := Finset.mem_filter.mp ht
          have ht0 : t ≠ 0 := (Finset.mem_erase.mp htU).1
          refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨neg_ne_zero.mpr ht0, Finset.mem_univ _⟩, ?_⟩
          rwa [ZMod.neg_val, if_neg ht0]
        · intro t1 _ t2 _ h; exact neg_inj.mp h
        · intro t ht
          obtain ⟨htU, hmdvd⟩ := Finset.mem_filter.mp ht
          have ht0 : t ≠ 0 := (Finset.mem_erase.mp htU).1
          refine ⟨-t, ?_, neg_neg t⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨neg_ne_zero.mpr ht0, Finset.mem_univ _⟩, ?_⟩
          rw [ZMod.neg_val, if_neg ht0]
          have hlt := ZMod.val_lt t
          rwa [Nat.sub_sub_self hlt.le]
      omega
    calc
      T.card ≤ (T1 ∪ T2).card := Finset.card_le_card hsub
      _ ≤ T1.card + T2.card := Finset.card_union_le _ _
      _ ≤ 2 * ((q - 1) / m) := by omega
  have hbad_lt : (D.biUnion bad).card < U.card := by
    have hq1pos : 0 < q - 1 := by omega
    calc
      (D.biUnion bad).card ≤ ∑ d ∈ D, (bad d).card := Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ D, (2 * ((q - 1) / m)) := Finset.sum_le_sum hbad_card
      _ = D.card * (2 * ((q - 1) / m)) := by simp
      _ < q - 1 := by
        by_cases hk : (q - 1) / m = 0
        · rw [hk]
          simp
          omega
        · have hkpos : 0 < (q - 1) / m := Nat.pos_of_ne_zero hk
          have h1 : 2 * D.card ≤ m - 1 := by omega
          have hmul : D.card * (2 * ((q - 1) / m)) = (2 * D.card) * ((q - 1) / m) := by ring
          rw [hmul]
          have h2 : (2 * D.card) * ((q - 1) / m) ≤ (m - 1) * ((q - 1) / m) :=
            Nat.mul_le_mul_right _ h1
          have h3 : (m - 1) * ((q - 1) / m) < m * ((q - 1) / m) :=
            Nat.mul_lt_mul_of_pos_right (by omega) hkpos
          have h4 : m * ((q - 1) / m) ≤ q - 1 := Nat.mul_div_le (q - 1) m
          omega
      _ = U.card := hU_card.symm
  have hnot_sub : ¬ U ⊆ D.biUnion bad := fun hsub =>
    not_lt_of_ge (Finset.card_le_card hsub) hbad_lt
  obtain ⟨r, hrU, hr_good⟩ := Finset.not_subset.mp hnot_sub
  have hr0 : r ≠ 0 := (Finset.mem_erase.mp hrU).1
  let A1 : Finset ℕ := S.filter fun a => (r * (a : ZMod q)).val < q / 2
  let A2 : Finset ℕ := S.filter fun a => q / 2 ≤ (r * (a : ZMod q)).val
  have hcard_split : A1.card + A2.card = S.card := by
    have hdisj : Disjoint A1 A2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hunion : A1 ∪ A2 = S := by
      ext a; simp only [A1, A2, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro ha; rcases lt_or_ge (r * (a : ZMod q)).val (q / 2) with h | h
        · exact Or.inl ⟨ha, h⟩
        · exact Or.inr ⟨ha, h⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hS'_ex : ∃ S' : Finset ℕ, S' ⊆ S ∧ S.card ≤ 2 * S'.card ∧
      (S'.Nonempty) ∧
      ∀ a ∈ S', ∀ b ∈ S',
        |(((r * (a : ZMod q)).val : ℤ) - ((r * (b : ZMod q)).val : ℤ))| ≤ (q / 2 : ℕ) := by
    rcases le_total A1.card A2.card with h | h
    · refine ⟨A2, Finset.filter_subset _ _, by omega, ?_, ?_⟩
      · exact Finset.card_pos.mp (by have : 0 < S.card := hS.card_pos; omega)
      · intro a ha b hb
        have ha1 := (Finset.mem_filter.mp ha).2
        have hb1 := (Finset.mem_filter.mp hb).2
        have ha2 := ZMod.val_lt (r * (a : ZMod q))
        have hb2 := ZMod.val_lt (r * (b : ZMod q))
        obtain ⟨k, hk⟩ := hq_odd
        rw [abs_le]; constructor <;> omega
    · refine ⟨A1, Finset.filter_subset _ _, by omega, ?_, ?_⟩
      · exact Finset.card_pos.mp (by have : 0 < S.card := hS.card_pos; omega)
      · intro a ha b hb
        have ha1 := (Finset.mem_filter.mp ha).2
        have hb1 := (Finset.mem_filter.mp hb).2
        rw [abs_le]; constructor <;> omega
  obtain ⟨S', hS'_sub, hS'_card, hS'_ne, hS'_diam⟩ := hS'_ex
  let y : ℕ → ℤ := fun a => ((r * (a : ZMod q)).val : ℤ)
  let ψ : ℕ → ZMod m := fun a => ((r * (a : ZMod q)).val : ZMod m)
  refine ⟨S', ψ, hS'_sub, hS'_card, ?_⟩
  have hgood : ∀ d ∈ D, ¬ (m ∣ (r * (d : ZMod q)).val ∨ m ∣ (q - (r * (d : ZMod q)).val)) := by
    intro d hd hb
    exact hr_good (Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_filter.mpr ⟨hrU, hb⟩⟩)
  have hw_lt : ∀ a ∈ S', ∀ b ∈ S', ∀ c ∈ S', ∀ d ∈ S',
      |y a + y b - y c - y d| < (q : ℤ) := by
    intro a ha b hb c hc d hd
    have h1 := hS'_diam a ha c hc
    have h2 := hS'_diam b hb d hd
    have htri : |y a + y b - y c - y d| ≤ |y a - y c| + |y b - y d| := by
      have : y a + y b - y c - y d = (y a - y c) + (y b - y d) := by dsimp [y]; ring
      rw [this]; exact abs_add_le _ _
    obtain ⟨k, hk⟩ := hq_odd
    dsimp [y] at htri ⊢
    omega
  intro a ha b hb c hc d hd
  let e : ℤ := (a : ℤ) + (b : ℤ) - (c : ℤ) - (d : ℤ)
  have hw_modq : ((y a + y b - y c - y d : ℤ) : ZMod q) = r * (e : ZMod q) := by
    simp only [y, e, Int.cast_sub, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
    ring
  have hw_modm : ((y a + y b - y c - y d : ℤ) : ZMod m) =
      (ψ a + ψ b) - (ψ c + ψ d) := by
    simp only [y, ψ, e, Int.cast_sub, Int.cast_add, Int.cast_natCast]
    ring
  have hw_abs := hw_lt a ha b hb c hc d hd
  constructor
  · intro heq
    have he0 : e = 0 := by
      dsimp [e]
      omega
    have hzero_q : ((y a + y b - y c - y d : ℤ) : ZMod q) = 0 := by
      rw [hw_modq, he0, Int.cast_zero, mul_zero]
    have hdvd_q : (q : ℤ) ∣ (y a + y b - y c - y d) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero_q
    have hw0 : y a + y b - y c - y d = 0 := by
      by_contra hne
      have hpos : 0 < (y a + y b - y c - y d).natAbs := Int.natAbs_pos.mpr hne
      have hdvd_n : q ∣ (y a + y b - y c - y d).natAbs := Int.natCast_dvd.mp hdvd_q
      have hle : q ≤ (y a + y b - y c - y d).natAbs := Nat.le_of_dvd hpos hdvd_n
      have hcast : (((y a + y b - y c - y d).natAbs : ℕ) : ℤ) =
          |y a + y b - y c - y d| := Int.natCast_natAbs _
      omega
    have hzero_m : ((y a + y b - y c - y d : ℤ) : ZMod m) = 0 := by
      rw [hw0, Int.cast_zero]
    rw [hw_modm, sub_eq_zero] at hzero_m
    exact hzero_m
  · intro hψ
    by_contra hne
    have he0 : e ≠ 0 := by
      intro he
      apply hne
      dsimp [e] at he
      omega
    have he_mem : e ∈ D := by
      dsimp [D, diffSet]
      have hsum1 : ((a : ℤ) + (b : ℤ)) ∈ castSet S + castSet S := by
        rw [Finset.mem_add]
        exact ⟨(a : ℤ), Finset.mem_image.mpr ⟨a, hS'_sub ha, rfl⟩,
          (b : ℤ), Finset.mem_image.mpr ⟨b, hS'_sub hb, rfl⟩, rfl⟩
      have hsum2 : ((c : ℤ) + (d : ℤ)) ∈ castSet S + castSet S := by
        rw [Finset.mem_add]
        exact ⟨(c : ℤ), Finset.mem_image.mpr ⟨c, hS'_sub hc, rfl⟩,
          (d : ℤ), Finset.mem_image.mpr ⟨d, hS'_sub hd, rfl⟩, rfl⟩
      refine Finset.mem_erase.mpr ⟨he0, Finset.mem_sub.mpr ?_⟩
      refine ⟨(a : ℤ) + (b : ℤ), hsum1, (c : ℤ) + (d : ℤ), hsum2, ?_⟩
      dsimp [e]; ring
    have hnotbad := hgood e he_mem
    have hdvd_m : (m : ℤ) ∣ (y a + y b - y c - y d) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      rw [hw_modm, hψ, sub_self]
    have hw_ne : (y a + y b - y c - y d) ≠ 0 := by
      intro hw0
      have h0 : ((y a + y b - y c - y d : ℤ) : ZMod q) = 0 := by rw [hw0, Int.cast_zero]
      rw [hw_modq] at h0
      exact mul_ne_zero hr0 (hd_ne_zero e he_mem) h0
    let v : ℕ := (r * (e : ZMod q)).val
    have hv_lt : v < q := ZMod.val_lt _
    have hdiff_modq : (((y a + y b - y c - y d) - (v : ℤ) : ℤ) : ZMod q) = 0 := by
      rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, hw_modq, sub_self]
    have hdvd_q : (q : ℤ) ∣ ((y a + y b - y c - y d) - (v : ℤ)) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hdiff_modq
    obtain ⟨k, hk⟩ := hdvd_q
    have hcases : k = 0 ∨ k = -1 := by
      have habs := abs_lt.mp hw_abs
      have hv0 : 0 ≤ (v : ℤ) := by positivity
      have hvp : (v : ℤ) < (q : ℤ) := by exact_mod_cast hv_lt
      have : (q : ℤ) * k < (q : ℤ) := by omega
      have : -2 < k := by nlinarith
      have : k < 1 := by nlinarith
      omega
    rcases hcases with rfl | rfl
    · have hwv : (y a + y b - y c - y d) = (v : ℤ) := by omega
      rw [hwv] at hdvd_m
      exact hnotbad (Or.inl (Int.natCast_dvd_natCast.mp hdvd_m))
    · have hwv : -(y a + y b - y c - y d) = ((q - v : ℕ) : ℤ) := by omega
      have hdvd_neg : (m : ℤ) ∣ -(y a + y b - y c - y d) := dvd_neg.mpr hdvd_m
      rw [hwv] at hdvd_neg
      exact hnotbad (Or.inr (Int.natCast_dvd_natCast.mp hdvd_neg))

end RuzsaScratch

namespace RuzsaScratch

lemma castSet_add (S T : Finset ℕ) : castSet (S + T) = castSet S + castSet T := by
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
    rw [Finset.mem_add]
    exact ⟨(a : ℤ), Finset.mem_image.mpr ⟨a, ha, rfl⟩,
      (b : ℤ), Finset.mem_image.mpr ⟨b, hb, rfl⟩, by push_cast; ring⟩
  · intro hz
    rw [Finset.mem_add] at hz
    obtain ⟨z1, hz1, z2, hz2, rfl⟩ := hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz2
    dsimp [castSet]
    refine Finset.mem_image.mpr ⟨a + b, Finset.mem_add.mpr ⟨a, ha, b, hb, rfl⟩, ?_⟩
    push_cast
    ring

lemma castSet_card (S : Finset ℕ) : (castSet S).card = S.card := by
  dsimp [castSet]
  exact Finset.card_image_of_injective S (fun a b h => by exact_mod_cast h)

lemma diffSet_card_le (S : Finset ℕ) (hS : S.Nonempty) :
    (diffSet S).card ≤ (S + S + S + S).card ^ 2 / S.card := by
  classical
  let C : Finset ℤ := castSet S
  let X : Finset ℤ := C + C
  have hX : X = castSet (S + S) := by
    dsimp [X, C]
    rw [castSet_add]
  have hXX : X + X = castSet (S + S + S + S) := by
    calc
      X + X = castSet (S + S) + castSet (S + S) := by rw [hX]
      _ = castSet ((S + S) + (S + S)) := (castSet_add (S + S) (S + S)).symm
      _ = castSet (S + S + S + S) := by
        congr 1
        simp only [add_assoc]
  have hXX_card : (X + X).card = (S + S + S + S).card := by
    rw [hXX, castSet_card]
  have htri := Finset.ruzsa_triangle_inequality_sub_add_add X X X
  -- (X - X).card * X.card ≤ (X + X).card * (X + X).card
  have hsX : S.card ≤ X.card := by
    rw [← castSet_card S]
    obtain ⟨a0, ha0⟩ := hS
    let f : ℤ → ℤ := fun x => (a0 : ℤ) + x
    have hmaps : Set.MapsTo f (castSet S : Set ℤ) (X : Set ℤ) := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_add]
      exact ⟨(a0 : ℤ), Finset.mem_image.mpr ⟨a0, ha0, rfl⟩, x, hx, rfl⟩
    have hinj : Set.InjOn f (castSet S : Set ℤ) := by
      intro x _ y _ hxy
      dsimp [f] at hxy
      omega
    exact Finset.card_le_card_of_injOn f hmaps hinj
  have hD_le_X : (diffSet S).card ≤ (X - X).card := by
    refine Finset.card_le_card ?_
    intro z hz
    dsimp [diffSet, X, C] at hz ⊢
    exact (Finset.mem_erase.mp hz).2
  have hmul : (diffSet S).card * S.card ≤ (X + X).card * (X + X).card := by
    calc
      (diffSet S).card * S.card ≤ (X - X).card * S.card := Nat.mul_le_mul_right _ hD_le_X
      _ ≤ (X - X).card * X.card := Nat.mul_le_mul_left _ hsX
      _ ≤ (X + X).card * (X + X).card := htri
  have hspos : 0 < S.card := Finset.card_pos.mpr hS
  have hfinal : (diffSet S).card * S.card ≤ (S + S + S + S).card ^ 2 := by
    have : (X + X).card * (X + X).card = (S + S + S + S).card ^ 2 := by
      rw [hXX_card, sq]
    rwa [this] at hmul
  rw [Nat.le_div_iff_mul_le hspos]
  exact hfinal

end RuzsaScratch

namespace RuzsaScratch

def repMod (m : ℕ) (z : ZMod m) : ℕ :=
  if z = 0 then m else z.val

lemma repMod_mem (m : ℕ) [NeZero m] (z : ZMod m) :
    repMod m z ∈ Finset.Icc 1 m := by
  rw [Finset.mem_Icc]
  unfold repMod
  have hmpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  by_cases hz : z = 0
  · simp only [hz, if_true]
    omega
  · simp only [hz, if_false]
    have hval_pos : 0 < z.val := Nat.pos_of_ne_zero fun h => hz ((ZMod.val_eq_zero z).mp h)
    have hval_lt : z.val < m := ZMod.val_lt z
    omega

lemma repMod_cast (m : ℕ) [NeZero m] (z : ZMod m) :
    ((repMod m z : ℕ) : ZMod m) = z := by
  unfold repMod
  by_cases hz : z = 0
  · simp [hz, ZMod.natCast_self]
  · simp [hz, ZMod.natCast_zmod_val]

lemma repMod_injective (m : ℕ) [NeZero m] :
    Function.Injective (repMod m) := by
  intro z1 z2 h
  unfold repMod at h
  have hmpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  by_cases h1 : z1 = 0 <;> by_cases h2 : z2 = 0
  · simp [h1, h2]
  · simp only [h1, h2, if_true, if_false] at h
    have := ZMod.val_lt z2
    omega
  · simp only [h1, h2, if_true, if_false] at h
    have := ZMod.val_lt z1
    omega
  · simp only [h1, h2, if_false] at h
    exact ZMod.val_injective m h

lemma apFree_no_ap {A : Set ℕ} {k : ℕ} (hk : 1 < k)
    (hA : Set.IsAPOfLengthFree A k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  rintro ⟨a, d, hd, hterms⟩
  let f : ℕ → ℕ := fun i => a + i * d
  let T : Finset ℕ := (Finset.range k).image f
  have hf : Function.Injective f := by
    intro i j hij
    dsimp [f] at hij
    have h1 : i * d = j * d := Nat.add_left_cancel hij
    exact Nat.eq_of_mul_eq_mul_right hd h1
  have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨i, by exact_mod_cast (Finset.mem_range.mp hi), by simp [f]⟩
    · rintro ⟨n, hn, rfl⟩
      have hnk : n < k := by exact_mod_cast hn
      dsimp [T]
      exact Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hnk, by simp [f, nsmul_eq_mul]⟩
  have hcard : T.card = k := by
    dsimp [T]
    rw [Finset.card_image_of_injective _ hf]
    simp
  have hsub : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hterms i (Finset.mem_range.mp hi)
  have hAP : Set.IsAPOfLength ((T : Finset ℕ) : Set ℕ) (k : ℕ∞) := by
    refine ⟨a, d, ?_, hT⟩
    simp [hcard]
  exact hk'.not_ge (hA _ hsub hAP)

end RuzsaScratch

namespace RuzsaScratch

lemma modeled_ap_free
    (m : ℕ) [NeZero m] (S' A : Finset ℕ) (hS'A : S' ⊆ A) (ψ : ℕ → ZMod m)
    (hF : ∀ a ∈ S', ∀ b ∈ S', ∀ c ∈ S', ∀ d ∈ S',
      a + b = c + d ↔ ψ a + ψ b = ψ c + ψ d)
    (k : ℕ) (hk : 4 ≤ k) (hA : (A : Set ℕ).IsAPOfLengthFree k) :
    ((S'.image (fun a => repMod m (ψ a)) : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  classical
  let f : ℕ → ℕ := fun a => repMod m (ψ a)
  let B : Finset ℕ := S'.image f
  have hψ_inj : ∀ a ∈ S', ∀ b ∈ S', ψ a = ψ b → a = b := by
    intro a ha b hb h
    have h2 : ψ a + ψ a = ψ b + ψ b := by rw [h]
    have haa : a + a = b + b := (hF a ha a ha b hb b hb).mpr h2
    omega
  have hf_inj : ∀ a ∈ S', ∀ b ∈ S', f a = f b → a = b := by
    intro a ha b hb h
    exact hψ_inj a ha b hb (repMod_injective m h)
  have hno : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ (A : Set ℕ) :=
    apFree_no_ap (by omega) hA
  intro t htB htAP
  exfalso
  obtain ⟨a0, d0, hwith⟩ := htAP
  have hd0_pos : 0 < d0 := by
    rcases Nat.eq_zero_or_pos d0 with hd0 | hpos
    · exfalso
      have ht_single : t = {a0} := by
        ext z
        constructor
        · intro hz
          rw [hwith.eq] at hz
          obtain ⟨n, hn, hzeq⟩ := hz
          have hza : z = a0 := by
            rw [hd0] at hzeq
            simpa using hzeq.symm
          simp [hza]
        · intro hz
          simp only [Set.mem_singleton_iff] at hz
          rw [hz, hwith.eq]
          refine ⟨0, ?_, ?_⟩
          · exact_mod_cast (by omega : (0 : ℕ) < k)
          · simp [hd0]
      have hcard1 : ENat.card t = 1 := by rw [ht_single]; simp
      have hk1eq : (k : ℕ∞) = 1 := by rw [← hwith.card, hcard1]
      have hk1 : k = 1 := by exact_mod_cast hk1eq
      omega
    · exact hpos
  let b : ℕ → ℕ := fun i => a0 + i * d0
  have hbB : ∀ i, i < k → b i ∈ B := by
    intro i hi
    have hbt : b i ∈ t := by
      rw [hwith.eq]
      refine ⟨i, ?_, ?_⟩
      · exact_mod_cast hi
      · simp [b, nsmul_eq_mul]
    have := htB hbt
    simpa [B] using this
  have hex : ∀ i, i < k → ∃ x : ℕ, x ∈ S' ∧ f x = b i := by
    intro i hi
    have hmemB : b i ∈ B := hbB i hi
    dsimp [B] at hmemB
    obtain ⟨x, hxS, hxf⟩ := Finset.mem_image.mp hmemB
    exact ⟨x, hxS, hxf⟩
  let x : ℕ → ℕ := fun i => if hi : i < k then Classical.choose (hex i hi) else 0
  have hxS : ∀ i, i < k → x i ∈ S' := by
    intro i hi
    have hxi : x i = Classical.choose (hex i hi) := by simp [x, hi]
    rw [hxi]
    exact (Classical.choose_spec (hex i hi)).1
  have hxf : ∀ i, i < k → f (x i) = b i := by
    intro i hi
    have hxi : x i = Classical.choose (hex i hi) := by simp [x, hi]
    rw [hxi]
    exact (Classical.choose_spec (hex i hi)).2
  have hx_inj : ∀ i j, i < k → j < k → x i = x j → i = j := by
    intro i j hi hj hxij
    have hf_eq : f (x i) = f (x j) := by rw [hxij]
    have hbi_eq : b i = b j := by rw [← hxf i hi, ← hxf j hj]; exact hf_eq
    dsimp [b] at hbi_eq
    have hmul : i * d0 = j * d0 := Nat.add_left_cancel hbi_eq
    exact Nat.eq_of_mul_eq_mul_right hd0_pos hmul
  have hrel : ∀ i, i + 2 < k → x i + x (i + 2) = x (i + 1) + x (i + 1) := by
    intro i hi
    have hi0 : i < k := by omega
    have hi1 : i + 1 < k := by omega
    have hnat : f (x i) + f (x (i + 2)) = f (x (i + 1)) + f (x (i + 1)) := by
      rw [hxf i hi0, hxf (i + 2) hi, hxf (i + 1) hi1]
      dsimp [b]
      ring
    have hmod : ψ (x i) + ψ (x (i + 2)) = ψ (x (i + 1)) + ψ (x (i + 1)) := by
      have hcast := congrArg (fun n : ℕ => (n : ZMod m)) hnat
      simpa [f, repMod_cast, Nat.cast_add] using hcast
    exact (hF (x i) (hxS i hi0) (x (i + 2)) (hxS (i + 2) hi)
      (x (i + 1)) (hxS (i + 1) hi1) (x (i + 1)) (hxS (i + 1) hi1)).mpr hmod
  let delta : ℤ := (x 1 : ℤ) - (x 0 : ℤ)
  have hind : ∀ i, i < k → (x i : ℤ) = (x 0 : ℤ) + (i : ℤ) * delta := by
    intro i
    induction i using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      rcases n with _ | n
      · simp
      rcases n with _ | n
      · push_cast
        ring
      · have hreln := hrel n (by omega : n + 2 < k)
        have hxn : (x n : ℤ) = (x 0 : ℤ) + (n : ℤ) * delta :=
          ih n (by omega) (by omega)
        have hxn1 : (x (n + 1) : ℤ) = (x 0 : ℤ) + ((n + 1 : ℕ) : ℤ) * delta :=
          ih (n + 1) (by omega) (by omega)
        have hz : (x n : ℤ) + (x (n + 2) : ℤ) = (x (n + 1) : ℤ) + (x (n + 1) : ℤ) := by
          exact_mod_cast hreln
        have h3 : (x (n + 2) : ℤ) = 2 * (x (n + 1) : ℤ) - (x n : ℤ) := by linarith
        rw [h3, hxn, hxn1]
        push_cast
        ring
  have hk1 : 1 < k := by omega
  have hk0 : 0 < k := by omega
  have hdelta_ne : delta ≠ 0 := by
    intro hd
    have heq : (x 1 : ℤ) = (x 0 : ℤ) := by
      dsimp [delta] at hd
      linarith
    have heqnat : x 1 = x 0 := by exact_mod_cast heq
    have h10 : (1 : ℕ) = 0 := hx_inj 1 0 hk1 hk0 heqnat
    omega
  rcases lt_or_gt_of_ne hdelta_ne with hneg | hpos
  · let d : ℕ := x 0 - x 1
    have hxle : x 1 ≤ x 0 := by
      have : (x 1 : ℤ) ≤ (x 0 : ℤ) := by dsimp [delta] at hneg; omega
      exact_mod_cast this
    have hdcast : (d : ℤ) = (x 0 : ℤ) - (x 1 : ℤ) := by
      dsimp [d]
      exact Nat.cast_sub hxle
    have hdpos : 0 < d := by
      have : (0 : ℤ) < (d : ℤ) := by
        rw [hdcast]
        dsimp [delta] at hneg
        linarith
      exact_mod_cast this
    have hdelta_eq : delta = -(d : ℤ) := by
      dsimp [delta]
      rw [hdcast]
      ring
    have hxi : ∀ j, j < k → x (k - 1 - j) = x (k - 1) + j * d := by
      intro j hj
      have hle : j ≤ k - 1 := by omega
      have hi : k - 1 - j < k := by omega
      have hz : (x (k - 1 - j) : ℤ) = ((x (k - 1) + j * d : ℕ) : ℤ) := by
        rw [hind (k - 1 - j) hi]
        have hsub : ((k - 1 - j : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) - (j : ℤ) := by
          exact Nat.cast_sub hle
        rw [hsub, hdelta_eq]
        have hkm : (x (k - 1) : ℤ) = (x 0 : ℤ) + ((k - 1 : ℕ) : ℤ) * delta :=
          hind (k - 1) (by omega)
        rw [hdelta_eq] at hkm
        push_cast
        rw [hkm]
        ring
      exact_mod_cast hz
    exact hno ⟨x (k - 1), d, hdpos, fun j hj => by
      have hi : k - 1 - j < k := by omega
      have hmem : x (k - 1 - j) ∈ A := hS'A (hxS (k - 1 - j) hi)
      rw [hxi j hj] at hmem
      exact hmem⟩
  · let d : ℕ := x 1 - x 0
    have hxle : x 0 ≤ x 1 := by
      have : (x 0 : ℤ) ≤ (x 1 : ℤ) := by dsimp [delta] at hpos; omega
      exact_mod_cast this
    have hdcast : (d : ℤ) = (x 1 : ℤ) - (x 0 : ℤ) := by
      dsimp [d]
      exact Nat.cast_sub hxle
    have hdpos : 0 < d := by
      have : (0 : ℤ) < (d : ℤ) := by
        rw [hdcast]
        dsimp [delta] at hpos
        linarith
      exact_mod_cast this
    have hxi : ∀ i, i < k → x i = x 0 + i * d := by
      intro i hi
      have hz : (x i : ℤ) = ((x 0 + i * d : ℕ) : ℤ) := by
        rw [hind i hi]
        have hdelta_eq : delta = (d : ℤ) := by
          dsimp [delta]
          rw [← hdcast]
        rw [hdelta_eq]
        push_cast
        ring
      exact_mod_cast hz
    exact hno ⟨x 0, d, hdpos, fun i hi => by
      have hmem : x i ∈ A := hS'A (hxS i hi)
      rw [← hxi i hi]
      exact hmem⟩

end RuzsaScratch

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H1_R2.H2 := by
  intro N S A hSA hNpos
  classical
  by_cases hSne : S.Nonempty
  · let D : Finset ℤ := RuzsaScratch.diffSet S
    let m : ℕ := 2 * D.card + 1
    have hm : 2 * (RuzsaScratch.diffSet S).card < m := by
      dsimp [m, D]
      omega
    obtain ⟨S', ψ, hS'sub, hS'card, hF⟩ :=
      RuzsaScratch.ruzsa_model_core S hSne m hm
    haveI : NeZero m := ⟨by dsimp [m]; omega⟩
    let f : ℕ → ℕ := fun a => RuzsaScratch.repMod m (ψ a)
    let B : Finset ℕ := S'.image f
    let Q : ℕ := (S + S + S + S).card ^ 2 / max 1 S.card
    let M : ℕ := max N m
    have hSpos : 0 < S.card := Finset.card_pos.mpr hSne
    have hmax : max 1 S.card = S.card := by omega
    have hDle : D.card ≤ Q := by
      dsimp [Q, D]
      rw [hmax]
      exact RuzsaScratch.diffSet_card_le S hSne
    have hψ_inj : ∀ a ∈ S', ∀ b ∈ S', ψ a = ψ b → a = b := by
      intro a ha b hb h
      have h2 : ψ a + ψ a = ψ b + ψ b := by rw [h]
      have haa : a + a = b + b := (hF a ha a ha b hb b hb).mpr h2
      omega
    have hf_inj : ∀ a ∈ S', ∀ b ∈ S', f a = f b → a = b := by
      intro a ha b hb h
      exact hψ_inj a ha b hb (RuzsaScratch.repMod_injective m h)
    have hBcard : B.card = S'.card := by
      have hge : S'.card ≤ B.card := by
        refine Finset.card_le_card_of_injOn f ?_ ?_
        · intro a ha
          exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
        · intro a ha b hb h
          exact hf_inj a ha b hb h
      have hle : B.card ≤ S'.card := by
        dsimp [B]
        exact Finset.card_image_le
      omega
    refine ⟨M, B, le_max_left N m, ?_, ?_, ?_, ?_⟩
    · have hN1 : 1 ≤ N := hNpos
      have hQ0 : 0 ≤ Q := Nat.zero_le _
      have hm_le : m ≤ 16 * (N + Q) := by
        dsimp [m]
        omega
      have hN_le : N ≤ 16 * (N + Q) := by omega
      exact max_le hN_le hm_le
    · intro b hb
      dsimp [B] at hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      have hmem : RuzsaScratch.repMod m (ψ a) ∈ Finset.Icc 1 m :=
        RuzsaScratch.repMod_mem m (ψ a)
      exact Finset.Icc_subset_Icc le_rfl (le_max_right N m) hmem
    · omega
    · intro k hk hAfree
      have hS'A : S' ⊆ A := Subset.trans hS'sub hSA
      have hmod := RuzsaScratch.modeled_ap_free m S' A hS'A ψ hF k hk hAfree
      simpa [B, f] using hmod
  · have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
    refine ⟨max N 1, ∅, le_max_left N 1, ?_, ?_, ?_, ?_⟩
    · have hN1 : 1 ≤ N := hNpos
      have hQ0 : 0 ≤ (S + S + S + S).card ^ 2 / max 1 S.card := Nat.zero_le _
      have hN_le : N ≤ 16 * (N + (S + S + S + S).card ^ 2 / max 1 S.card) := by omega
      have h1_le : 1 ≤ 16 * (N + (S + S + S + S).card ^ 2 / max 1 S.card) := by omega
      exact max_le hN_le h1_le
    · intro b hb
      simp at hb
    · rw [hSempty]
      simp
    · intro k hk hAfree t htB htAP
      exfalso
      have htB' : t ⊆ (∅ : Set ℕ) := by simpa using htB
      have hte : t = ∅ := Set.Subset.antisymm htB' (Set.empty_subset t)
      rw [hte] at htAP
      exact (Set.not_isAPOfLength_empty (l := (k : ℕ∞))
        (by exact_mod_cast (by omega : 0 < k))) htAP

