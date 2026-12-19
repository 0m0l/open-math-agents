import OMAReductions.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2

/-!
Step H1 of reduction R1.H2.R2 of Wilf's conjecture: Wilf's inequality when the multiplicity is
at most twice the embedding dimension (and the conductor exceeds three times the multiplicity).
This is the theorem of A. Sammartano, Numerical semigroups with large embedding dimension
satisfy Wilf's conjecture, Semigroup Forum 85 (2012), arXiv:1111.1863. The argument below
follows his interval counting with the Apery set, reorganised so that it needs neither the
Froberg-Gottlieb-Haggkvist type bound nor the case of embedding dimension at most three.
-/

namespace WilfR2H1Aux

open AddSubmonoid WilfNumericalSemigroupConjecture

theorem fin1 {m e c n L ρ : ℕ} (hc : c = L * m + ρ) (hρ : ρ ≤ m) (he : m ≤ 2 * e)
    (hn : 2 * L + 2 ≤ n) : c ≤ e * n := by
  have h1 : e * (2 * L + 2) ≤ e * n := Nat.mul_le_mul_left e hn
  have h2 : m * (L + 1) ≤ 2 * e * (L + 1) := Nat.mul_le_mul_right (L + 1) he
  subst hc
  nlinarith

theorem fin2 {m e c n L ρ : ℕ} (hc : c = L * m + ρ) (hρe : ρ ≤ e) (he : m ≤ 2 * e)
    (hn : 2 * L + 1 ≤ n) : c ≤ e * n := by
  have h1 : e * (2 * L + 1) ≤ e * n := Nat.mul_le_mul_left e hn
  have h2 : m * L ≤ 2 * e * L := Nat.mul_le_mul_right L he
  subst hc
  nlinarith

theorem lev {m N q r L ρ : ℕ} (hr : r < m) (h : L * m + ρ ≤ m * N + (q * m + r)) :
    L ≤ N + q ∧ (r < ρ → L + 1 ≤ N + q) := by
  constructor
  · by_contra hlt
    have : (N + q + 1) * m ≤ L * m := Nat.mul_le_mul_right m (by omega)
    nlinarith
  · intro hrρ
    by_contra hlt
    have : (N + q) * m ≤ L * m := Nat.mul_le_mul_right m (by omega)
    nlinarith

theorem qsum {m q1 q2 r1 r2 L ρ : ℕ} (hr1 : r1 < m) (hr2 : r2 < m) (hρ : ρ ≤ m)
    (h : q1 * m + r1 + (q2 * m + r2) < L * m + ρ + m) :
    q1 + q2 ≤ L + 1 ∧ (q1 + q2 = L + 1 → r1 < ρ ∧ r2 < ρ) := by
  constructor
  · by_contra hlt
    have : (L + 2) * m ≤ (q1 + q2) * m := Nat.mul_le_mul_right m (by omega)
    nlinarith
  · intro hq
    have : (q1 + q2) * m = (L + 1) * m := by rw [hq]
    constructor <;> nlinarith

theorem hard {m e L ρ n q1 q2 r1 r2 : ℕ} (he : m ≤ 2 * e) (hL : 1 ≤ L)
    (hρ1 : ρ ≤ r1) (hρ2 : ρ ≤ r2) (hr12 : r1 ≠ r2) (hr1 : r1 < m) (hr2 : r2 < m)
    (hq : q1 + q2 = L) (hn : 2 * L + 1 ≤ n) (hw : q1 * m + r1 < q2 * m + r2)
    (hcase : m ≤ e + 2 ∨ (m ≤ e + 3 ∧ 2 * (q2 * m + r2) < L * m + ρ + m)) :
    L * m + ρ ≤ e * n := by
  by_cases hρe : ρ ≤ e
  · exact fin2 rfl hρe he hn
  push Not at hρe
  rcases hcase with h2 | ⟨h3, hw2⟩
  · omega
  · have hem : e + 3 = m := by omega
    have hρm : ρ ≤ e + 1 := by omega
    by_cases hm7 : 7 ≤ m
    · have h1 : e * (2 * L + 1) ≤ e * n := Nat.mul_le_mul_left e hn
      have h4 : 4 * L ≤ e * L := Nat.mul_le_mul_right L (by omega)
      subst hem
      nlinarith
    · have hm6 : m = 6 := by omega
      subst hm6
      omega

theorem caseX {m c N0 N1 w1 n e : ℕ} (hm3 : 3 ≤ m) (hc : 3 * m < c) (h0 : c ≤ m * N0)
    (h1 : c ≤ m * N1 + w1) (hw : 2 * w1 < c + m) (he : m ≤ e + 1) (hn : N0 + N1 ≤ n) :
    c ≤ e * n := by
  have key : c + (N0 + N1) ≤ m * (N0 + N1) := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [zero_add] at *
      omega
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      by_contra hlt
      push Not at hlt
      have hB : (j + 4) * (N0 + N1) + 1 ≤ c := by nlinarith
      have hA : 3 * c ≤ 2 * (j + 4) * (N0 + N1) + j + 4 := by nlinarith
      have hB2 := Nat.mul_le_mul_left (2 * (j + 4)) hB
      have hA2 := Nat.mul_le_mul_left (j + 4) hA
      have hC : (j + 1) * (3 * j + 13) ≤ (j + 1) * c := Nat.mul_le_mul_left (j + 1) (by omega)
      nlinarith
  have h2 : m * (N0 + N1) ≤ (e + 1) * (N0 + N1) := Nat.mul_le_mul_right _ he
  have h3 : e * (N0 + N1) ≤ e * n := Nat.mul_le_mul_left e hn
  nlinarith

theorem mulmem {S : AddSubmonoid ℕ} {m : ℕ} (hmS : m ∈ S) (k : ℕ) : m * k ∈ S := by
  have := S.nsmul_mem hmS k
  rwa [smul_eq_mul, Nat.mul_comm] at this

theorem step {S : AddSubmonoid ℕ} {m : ℕ} (hm : 0 < m) {Ap : ℕ → ℕ}
    (hApmod : ∀ r, Ap r % m = r % m) (hApmin : ∀ r x, x ∈ S → x % m = r % m → Ap r ≤ x)
    (r y : ℕ) (hy : y ∈ S) : Ap r ≠ y + m := by
  intro h
  have h1 : y % m = r % m := by
    rw [← hApmod r, h, Nat.add_mod_right]
  have := hApmin r y hy h1
  omega

theorem apeq {S : AddSubmonoid ℕ} {m : ℕ} (hm : 0 < m) (hmS : m ∈ S) {Ap : ℕ → ℕ}
    (hApS : ∀ r, Ap r ∈ S) (hApmod : ∀ r, Ap r % m = r % m)
    (hApmin : ∀ r x, x ∈ S → x % m = r % m → Ap r ≤ x)
    (r a b : ℕ) (haS : a ∈ S) (hbS : b ∈ S) (h : Ap r = a + b) : a = Ap (a % m) := by
  have hle : Ap (a % m) ≤ a := hApmin _ a haS (Nat.mod_mod _ _).symm
  have hmod : a % m = Ap (a % m) % m := by rw [hApmod, Nat.mod_mod]
  obtain ⟨t, ht⟩ : m ∣ a - Ap (a % m) :=
    Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod)
  rcases Nat.eq_zero_or_pos t with h0 | htpos
  · subst h0
    omega
  exfalso
  have hx : Ap (a % m) + m * (t - 1) + b ∈ S :=
    add_mem (add_mem (hApS _) (mulmem hmS _)) hbS
  apply step hm hApmod hApmin r _ hx
  have : m * t = m * (t - 1) + m := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  omega

theorem decomp {S : AddSubmonoid ℕ} {m : ℕ} (hm : 0 < m) (hmS : m ∈ S) {Ap : ℕ → ℕ}
    (hApS : ∀ r, Ap r ∈ S) (hApmod : ∀ r, Ap r % m = r % m)
    (hApmin : ∀ r x, x ∈ S → x % m = r % m → Ap r ≤ x)
    (r a b : ℕ) (ha : 0 < a) (hb : 0 < b) (haS : a ∈ S) (hbS : b ∈ S) (h : Ap r = a + b) :
    ∃ α β, α ∈ Finset.Ico 1 m ∧ β ∈ Finset.Ico 1 m ∧ Ap r = Ap α + Ap β ∧
      r % m = (α + β) % m := by
  have h0 : Ap 0 = 0 := Nat.le_zero.mp (hApmin 0 0 S.zero_mem rfl)
  have ea := apeq hm hmS hApS hApmod hApmin r a b haS hbS h
  have eb := apeq hm hmS hApS hApmod hApmin r b a hbS haS (by omega)
  refine ⟨a % m, b % m, ?_, ?_, ?_, ?_⟩
  · rw [Finset.mem_Ico]
    refine ⟨?_, Nat.mod_lt _ hm⟩
    by_contra hz
    have : a % m = 0 := by omega
    rw [this, h0] at ea
    omega
  · rw [Finset.mem_Ico]
    refine ⟨?_, Nat.mod_lt _ hm⟩
    by_contra hz
    have : b % m = 0 := by omega
    rw [this, h0] at eb
    omega
  · rw [← ea, ← eb, h]
  · rw [← hApmod r, h, Nat.add_mod]

theorem count {S : AddSubmonoid ℕ} {m c : ℕ} (hm : 0 < m) (hmS : m ∈ S) (Ap N : ℕ → ℕ)
    (hApS : ∀ r, Ap r ∈ S) (hApmod : ∀ r, Ap r % m = r % m)
    (hN : ∀ r, ∀ k < N r, Ap r + m * k < c) (hc : S.conductor = c) (R : Finset ℕ)
    (hR : ∀ r ∈ R, r < m) : ∑ r ∈ R, N r ≤ sporadicCount S := by
  classical
  unfold sporadicCount
  rw [hc]
  have hcard : (R.biUnion fun r => (Finset.range (N r)).image fun k => Ap r + m * k).card =
      ∑ r ∈ R, N r := by
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro r _
      rw [Finset.card_image_of_injective, Finset.card_range]
      intro x y hxy
      have : m * x = m * y := by simpa using hxy
      exact Nat.eq_of_mul_eq_mul_left hm this
    · intro x hx y hy hxy
      rw [Finset.mem_coe] at hx hy
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_image, Finset.mem_range] at hz1 hz2
      obtain ⟨k1, _, rfl⟩ := hz1
      obtain ⟨k2, _, hk2⟩ := hz2
      have e1 : (Ap x + m * k1) % m = x := by
        rw [Nat.add_mul_mod_self_left, hApmod, Nat.mod_eq_of_lt (hR x hx)]
      have e2 : (Ap y + m * k2) % m = y := by
        rw [Nat.add_mul_mod_self_left, hApmod, Nat.mod_eq_of_lt (hR y hy)]
      rw [hk2] at e2
      exact hxy (e1.symm.trans e2)
  rw [← hcard]
  apply Finset.card_le_card
  intro z hz
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at hz
  obtain ⟨r, _, k, hk, rfl⟩ := hz
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨hN r k hk, add_mem (hApS r) (mulmem hmS k)⟩

theorem gens {S : AddSubmonoid ℕ} {m c : ℕ} (hm : 0 < m) (hmS : m ∈ S)
    (hmin : ∀ x, 0 < x → x ∈ S → m ≤ x) (hmem : ∀ y, c ≤ y → y ∈ S) (Ap : ℕ → ℕ)
    (hApS : ∀ r, Ap r ∈ S) (hApmod : ∀ r, Ap r % m = r % m) (T : Finset ℕ)
    (hT : ∀ r ∈ Finset.Ico 1 m, r ∉ T →
      ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ∈ S ∧ b ∈ S ∧ Ap r = a + b) :
    m ≤ S.embeddingDim + T.card := by
  classical
  set G := {x : ℕ | 0 < x ∧ x ∈ S ∧
      ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ∈ S ∧ b ∈ S ∧ x = a + b} with hG
  have hGfin : G.Finite := by
    apply (Set.finite_Iio (c + m + 1)).subset
    rintro x ⟨hx, hxS, hnot⟩
    simp only [Set.mem_Iio]
    by_contra hge
    exact hnot ⟨m, x - m, hm, by omega, hmS, hmem _ (by omega), by omega⟩
  set U := insert m ((Finset.Ico 1 m \ T).image Ap) with hU
  have hpos : ∀ r ∈ Finset.Ico 1 m, 0 < Ap r := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    by_contra h0
    have : Ap r = 0 := by omega
    have h2 := hApmod r
    rw [this, Nat.zero_mod, Nat.mod_eq_of_lt hr.2] at h2
    omega
  have hinj : Set.InjOn Ap (Finset.Ico 1 m \ T : Finset ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_Ico] at hx hy
    have h1 := hApmod x
    have h2 := hApmod y
    rw [hxy, Nat.mod_eq_of_lt hx.1.2] at h1
    rw [Nat.mod_eq_of_lt hy.1.2] at h2
    omega
  have hmU : m ∉ (Finset.Ico 1 m \ T).image Ap := by
    intro hmi
    simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_Ico] at hmi
    obtain ⟨r, ⟨⟨h1, h2⟩, _⟩, hr⟩ := hmi
    have := hApmod r
    rw [hr, Nat.mod_self, Nat.mod_eq_of_lt h2] at this
    omega
  have hUcard : U.card = (Finset.Ico 1 m \ T).card + 1 := by
    rw [hU, Finset.card_insert_of_notMem hmU, Finset.card_image_of_injOn hinj]
  have hsub : (U : Set ℕ) ⊆ G := by
    intro x hx
    rw [hU, Finset.coe_insert, Set.mem_insert_iff] at hx
    rcases hx with rfl | hx
    · refine ⟨hm, hmS, ?_⟩
      rintro ⟨a, b, ha, hb, haS, hbS, hab⟩
      have := hmin a ha haS
      omega
    · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_sdiff] at hx
      obtain ⟨r, ⟨hr, hrT⟩, rfl⟩ := hx
      exact ⟨hpos r hr, hApS r, hT r hr hrT⟩
  have h1 := Set.ncard_le_ncard hsub hGfin
  rw [Set.ncard_coe_finset] at h1
  have h2 := Finset.le_card_sdiff T (Finset.Ico 1 m)
  simp only [Nat.card_Ico] at h2
  have he : U.card ≤ S.embeddingDim := by
    unfold embeddingDim
    rw [← hG]
    exact h1
  omega

end WilfR2H1Aux

open AddSubmonoid WilfNumericalSemigroupConjecture WilfR2H1Aux in
theorem OMA.solution : OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2.H1 := by
  intro S hS h3 h2e
  classical
  set c := S.conductor with hc
  set m := sInf {x : ℕ | 0 < x ∧ x ∈ S} with hm
  set e := S.embeddingDim with he
  set n := sporadicCount S with hn
  have hcpos : 0 < c := by omega
  have hmem : ∀ y, c ≤ y → y ∈ S := fun y hy => hS.mem_of_conductor_le hy
  have hne : {x : ℕ | 0 < x ∧ x ∈ S}.Nonempty := ⟨c, hcpos, hmem c le_rfl⟩
  obtain ⟨hmpos, hmS⟩ : 0 < m ∧ m ∈ S := Nat.sInf_mem hne
  have hmin : ∀ x, 0 < x → x ∈ S → m ≤ x := fun x hx hxS => Nat.sInf_le ⟨hx, hxS⟩
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    have hall : ∀ y, y ∈ S := fun y => by
      have := mulmem hmS y
      rwa [hm1, one_mul] at this
    have : S.conductor ≤ 0 :=
      Nat.sInf_le (show (0 : ℕ) ∈ {c | ∀ y, c ≤ y → y ∈ S} from fun y _ => hall y)
    omega
  -- Apery set
  have hApex : ∀ r, ∃ a, a ∈ S ∧ a % m = r % m ∧ ∀ b, b ∈ S → b % m = r % m → a ≤ b := by
    intro r
    have hex : ∃ a, a ∈ S ∧ a % m = r % m :=
      ⟨m * c + r % m, hmem _ (by nlinarith [Nat.zero_le (r % m)]),
        by rw [Nat.mul_add_mod, Nat.mod_mod]⟩
    exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
      fun b hb hbm => Nat.find_min' hex ⟨hb, hbm⟩⟩
  choose Ap hApS hApmod hApmin using hApex
  have hAp0 : Ap 0 = 0 := Nat.le_zero.mp (hApmin 0 0 S.zero_mem rfl)
  have hAplt : ∀ r, Ap r < c + m := by
    intro r
    by_contra h
    exact step hmpos hApmod hApmin r (Ap r - m) (hmem _ (by omega)) (by omega)
  have hApge : ∀ r ∈ Finset.Ico 1 m, m ≤ Ap r := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    apply hmin _ _ (hApS r)
    by_contra h0
    have h00 : Ap r = 0 := by omega
    have h2 := hApmod r
    rw [h00, Nat.zero_mod, Nat.mod_eq_of_lt hr.2] at h2
    omega
  have hApr : ∀ r, r < m → Ap r % m = r := fun r hr => by rw [hApmod, Nat.mod_eq_of_lt hr]
  -- counts
  have hNex : ∀ r, ∃ K, c ≤ Ap r + m * K ∧ ∀ k < K, Ap r + m * k < c := by
    intro r
    have hex : ∃ K, c ≤ Ap r + m * K := ⟨c, by nlinarith⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun k hk => by
      have := Nat.find_min hex hk
      omega⟩
  choose N hN1 hN2 using hNex
  have hcnt := count hmpos hmS Ap N hApS hApmod hN2 hc.symm
  have hgen := gens hmpos hmS hmin hmem Ap hApS hApmod
  have hdec : ∀ r ∈ Finset.Ico 1 m,
      (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ∈ S ∧ b ∈ S ∧ Ap r = a + b) →
      ∃ α β, α ∈ Finset.Ico 1 m ∧ β ∈ Finset.Ico 1 m ∧ Ap r = Ap α + Ap β ∧
        r = (α + β) % m := by
    rintro r hr ⟨a, b, ha, hb, haS, hbS, h⟩
    obtain ⟨α, β, hα, hβ, h1, h2⟩ := decomp hmpos hmS hApS hApmod hApmin r a b ha hb haS hbS h
    rw [Finset.mem_Ico] at hr
    exact ⟨α, β, hα, hβ, h1, by rwa [Nat.mod_eq_of_lt hr.2] at h2⟩
  have hc0 : c ≤ m * N 0 := by have := hN1 0; rw [hAp0] at this; omega
  have hN0n : N 0 ≤ n := by
    have := hcnt {0} (by intro r hr; rw [Finset.mem_singleton] at hr; omega)
    rwa [Finset.sum_singleton] at this
  -- the case where no Apery element is a sum
  have hfree : (∀ r ∈ Finset.Ico 1 m,
      ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ∈ S ∧ b ∈ S ∧ Ap r = a + b) → c ≤ e * n := by
    intro hT
    have hme : m ≤ e + (∅ : Finset ℕ).card := hgen ∅ (fun r hr _ => hT r hr)
    rw [Finset.card_empty, add_zero] at hme
    calc c ≤ m * N 0 := hc0
      _ ≤ e * n := Nat.mul_le_mul hme hN0n
  have hI : (Finset.Ico 1 m).Nonempty := ⟨1, by rw [Finset.mem_Ico]; omega⟩
  obtain ⟨r1, hr1, hr1min⟩ := Finset.exists_min_image (Finset.Ico 1 m) Ap hI
  have hr1' := Finset.mem_Ico.mp hr1
  rcases Nat.lt_or_ge m 3 with hm3 | hm3
  · -- m = 2
    apply hfree
    intro r hr hng
    obtain ⟨α, β, hα, hβ, -, h2⟩ := hdec r hr hng
    rw [Finset.mem_Ico] at hr hα hβ
    have : m = 2 := by omega
    rw [this] at h2
    omega
  have hI2 : ((Finset.Ico 1 m).erase r1).Nonempty := by
    by_cases h : r1 = 1
    · exact ⟨2, by rw [Finset.mem_erase, Finset.mem_Ico]; omega⟩
    · exact ⟨1, by rw [Finset.mem_erase, Finset.mem_Ico]; omega⟩
  obtain ⟨r2, hr2, hr2min⟩ := Finset.exists_min_image ((Finset.Ico 1 m).erase r1) Ap hI2
  have hr2' := Finset.mem_erase.mp hr2
  have hr2'' := Finset.mem_Ico.mp hr2'.2
  have hw12 : Ap r1 ≤ Ap r2 := hr1min r2 hr2'.2
  have hlow : ∀ α ∈ Finset.Ico 1 m, α ≠ r1 → Ap r2 ≤ Ap α := fun α hα hne =>
    hr2min α (Finset.mem_erase.mpr ⟨hne, hα⟩)
  have hN01 : N 0 + N r1 ≤ n := by
    have := hcnt {0, r1} (by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      omega)
    rwa [Finset.sum_insert (by simp only [Finset.mem_singleton]; omega),
      Finset.sum_singleton] at this
  by_cases hX : c + m ≤ Ap r1 + Ap r2
  · -- case X
    have hsq : ∀ r ∈ Finset.Ico 1 m,
        (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ∈ S ∧ b ∈ S ∧ Ap r = a + b) →
        Ap r = Ap r1 + Ap r1 ∧ r = (r1 + r1) % m := by
      intro r hr hng
      obtain ⟨α, β, hα, hβ, h1, h2⟩ := hdec r hr hng
      have hA := hAplt r
      have ha1 := hr1min α hα
      have hb1 := hr1min β hβ
      have hαr : α = r1 := by
        by_contra hne
        have := hlow α hα hne
        omega
      have hβr : β = r1 := by
        by_contra hne
        have := hlow β hβ hne
        omega
      subst hαr hβr
      exact ⟨h1, h2⟩
    by_cases h2w : c + m ≤ 2 * Ap r1
    · apply hfree
      intro r hr hng
      have := (hsq r hr hng).1
      have := hAplt r
      omega
    · have hme : m ≤ e + ({(r1 + r1) % m} : Finset ℕ).card := by
        apply hgen
        intro r hr hrT hng
        apply hrT
        rw [Finset.mem_singleton]
        exact (hsq r hr hng).2
      rw [Finset.card_singleton] at hme
      exact caseX (w1 := Ap r1) (N1 := N r1) hm3 h3 hc0 (by have := hN1 r1; linarith) (by omega) hme hN01
  -- main case
  push Not at hX
  have hcL : c = (c - 1) / m * m + ((c - 1) % m + 1) := by
    have := Nat.div_add_mod' (c - 1) m
    omega
  have hρm : (c - 1) % m + 1 ≤ m := Nat.mod_lt _ hmpos
  set L := (c - 1) / m with hL
  set ρ := (c - 1) % m + 1 with hρ
  have hw1 : Ap r1 = Ap r1 / m * m + r1 := by
    have := Nat.div_add_mod' (Ap r1) m
    rw [hApr r1 hr1'.2] at this
    omega
  have hw2 : Ap r2 = Ap r2 / m * m + r2 := by
    have := Nat.div_add_mod' (Ap r2) m
    rw [hApr r2 hr2''.2] at this
    omega
  set q1 := Ap r1 / m with hq1
  set q2 := Ap r2 / m with hq2
  have hL1 : 1 ≤ L := by
    by_contra h0
    push Not at h0
    have hLm : L * m = 0 := by rw [Nat.lt_one_iff.mp h0, zero_mul]
    omega
  have l0 := lev (N := N 0) (q := 0) (r := 0) (L := L) (ρ := ρ) hmpos
    (by rw [← hcL]; simpa using hc0)
  have l1 := lev (N := N r1) (q := q1) (r := r1) (L := L) (ρ := ρ) hr1'.2
    (by rw [← hcL, ← hw1]; have := hN1 r1; linarith)
  have l2 := lev (N := N r2) (q := q2) (r := r2) (L := L) (ρ := ρ) hr2''.2
    (by rw [← hcL, ← hw2]; have := hN1 r2; linarith)
  have qs := qsum (q1 := q1) (q2 := q2) (L := L) (ρ := ρ) hr1'.2 hr2''.2 hρm
    (by rw [← hcL, ← hw1, ← hw2]; exact hX)
  have hN012 : N 0 + N r1 + N r2 ≤ n := by
    have := hcnt {0, r1, r2} (by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      omega)
    rwa [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_insert (by simp only [Finset.mem_singleton]; omega),
      Finset.sum_singleton, ← add_assoc] at this
  have hfin1 : 2 * L + 2 ≤ n → c ≤ e * n := fun hn2 => fin1 hcL hρm h2e hn2
  by_cases h3c : ∃ r3 ∈ Finset.Ico 1 m, r3 ≠ r1 ∧ r3 ≠ r2 ∧ Ap r3 < c
  · obtain ⟨r3, hr3, h31, h32, h3lt⟩ := h3c
    have hr3' := Finset.mem_Ico.mp hr3
    have hN3 : 1 ≤ N r3 := by
      by_contra h0
      have hz : N r3 = 0 := by omega
      have h5 := hN1 r3
      rw [hz, mul_zero, add_zero] at h5
      omega
    have := hcnt {0, r1, r2, r3} (by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      omega)
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_insert (by simp only [Finset.mem_singleton]; omega),
      Finset.sum_singleton] at this
    apply hfin1
    omega
  push Not at h3c
  by_cases hn2 : 2 * L + 2 ≤ n
  · exact hfin1 hn2
  have hqL : q1 + q2 = L := by omega
  have hρ1 : ρ ≤ r1 := by omega
  have hρ2 : ρ ≤ r2 := by omega
  have hn1 : 2 * L + 1 ≤ n := by omega
  have hw12' : q1 * m + r1 < q2 * m + r2 := by
    rw [← hw1, ← hw2]
    rcases Nat.lt_or_ge (Ap r1) (Ap r2) with h | h
    · exact h
    · exfalso
      have he12 : Ap r1 = Ap r2 := le_antisymm hw12 h
      have := hApr r1 hr1'.2
      rw [he12, hApr r2 hr2''.2] at this
      exact hr2'.1 this
  -- leftover: every Apery sum uses only r1 and r2
  have hpair : ∀ r ∈ Finset.Ico 1 m,
      (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ∈ S ∧ b ∈ S ∧ Ap r = a + b) →
      ∃ α β, (α = r1 ∨ α = r2) ∧ (β = r1 ∨ β = r2) ∧ Ap r = Ap α + Ap β ∧
        r = (α + β) % m := by
    intro r hr hng
    obtain ⟨α, β, hα, hβ, h1, h2⟩ := hdec r hr hng
    have hA := hAplt r
    have ha := hApge α hα
    have hb := hApge β hβ
    refine ⟨α, β, ?_, ?_, h1, h2⟩
    · by_contra hne
      push Not at hne
      have := h3c α hα hne.1 hne.2
      omega
    · by_contra hne
      push Not at hne
      have := h3c β hβ hne.1 hne.2
      omega
  have hcase : m ≤ e + 2 ∨ (m ≤ e + 3 ∧ 2 * (q2 * m + r2) < L * m + ρ + m) := by
    by_cases h22 : c + m ≤ 2 * Ap r2
    · left
      have hme : m ≤ e + ({(r1 + r1) % m, (r1 + r2) % m} : Finset ℕ).card := by
        apply hgen
        intro r hr hrT hng
        apply hrT
        obtain ⟨α, β, hα, hβ, h1, h2⟩ := hpair r hr hng
        have hA := hAplt r
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl
        · exact Or.inl h2
        · exact Or.inr h2
        · rw [Nat.add_comm] at h2
          exact Or.inr h2
        · omega
      have := Finset.card_le_two (a := (r1 + r1) % m) (b := (r1 + r2) % m)
      omega
    · right
      refine ⟨?_, by rw [← hw2, ← hcL]; omega⟩
      have hme : m ≤ e +
          ({(r1 + r1) % m, (r1 + r2) % m, (r2 + r2) % m} : Finset ℕ).card := by
        apply hgen
        intro r hr hrT hng
        apply hrT
        obtain ⟨α, β, hα, hβ, h1, h2⟩ := hpair r hr hng
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
        · rw [Nat.add_comm] at h2
          exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h2)
      have := Finset.card_le_three (a := (r1 + r1) % m) (b := (r1 + r2) % m) (c := (r2 + r2) % m)
      omega
  rw [hcL]
  exact hard h2e hL1 hρ1 hρ2 (Ne.symm hr2'.1) hr1'.2 hr2''.2 hqL hn1 hw12' hcase
