import OMAStatements.S_mo_131045

open OMA.S_mo_131045
open scoped commutatorElement

namespace OMA.P_mo_131045

open Subgroup Group

lemma criterion (G : Type) [Group G] :
    (∀ M : Subgroup G, IsCoatom M →
        (Subgroup.center M).map M.subtype = Subgroup.center G) ↔
      (∀ M : Subgroup G, IsCoatom M → Subgroup.center G ≤ M) ∧
        (∀ x : G, x ∉ Subgroup.center G →
          ¬ IsCoatom (Subgroup.centralizer ({x} : Set G))) := by
  constructor
  · intro h
    refine ⟨fun M hM x hx => ?_, fun x hx hc => ?_⟩
    · rw [← h M hM] at hx
      obtain ⟨y, _, rfl⟩ := hx
      exact y.property
    · apply hx
      rw [← h _ hc]
      have hm : x ∈ centralizer ({x} : Set G) := mem_centralizer_singleton_iff.mpr rfl
      refine ⟨⟨x, hm⟩, mem_center_iff.mpr ?_, rfl⟩
      intro y
      apply Subtype.ext
      exact mem_centralizer_singleton_iff.mp y.property
  · rintro ⟨hz, hc⟩ M hM
    apply le_antisymm
    · rintro x ⟨y, hy, rfl⟩
      by_contra hn
      have hle : M ≤ centralizer ({(y : G)} : Set G) := by
        intro z hz
        exact mem_centralizer_singleton_iff.mpr
          (congrArg Subtype.val (mem_center_iff.mp hy ⟨z, hz⟩))
      rcases hM.le_iff.mp hle with ht | hm
      · exact hn ((centralizer_eq_top_iff_subset.mp ht) (Set.mem_singleton _))
      · exact hc _ hn (hm.symm ▸ hM)
    · intro x hx
      refine ⟨⟨x, hz M hM hx⟩, mem_center_iff.mpr ?_, rfl⟩
      intro y
      apply Subtype.ext
      exact mem_center_iff.mp hx y

structure U (K : Type) where
  a : K
  b : K
  c : K
  d : K
  e : K
  f : K

variable {K : Type} [Field K]

def umul (x y : U K) : U K :=
  ⟨x.a+y.a, x.b+y.b, x.c+y.c, x.d+y.d+x.a*y.b,
    x.e+y.e+x.b*y.c, x.f+y.f+x.a*y.e+x.d*y.c⟩

def uone : U K := ⟨0,0,0,0,0,0⟩

def uinv (x : U K) : U K :=
  ⟨-x.a,-x.b,-x.c,-x.d+x.a*x.b,-x.e+x.b*x.c,
    -x.f+x.a*x.e+x.d*x.c-x.a*x.b*x.c⟩

instance : Group (U K) where
  mul := umul
  one := uone
  inv := uinv
  mul_assoc x y z := by
    change umul (umul x y) z = umul x (umul y z)
    simp only [umul, U.mk.injEq]
    ring_nf <;> simp
  one_mul x := by
    change umul uone x = x
    cases x; simp [umul, uone]
  mul_one x := by
    change umul x uone = x
    cases x; simp [umul, uone]
  inv_mul_cancel x := by
    change umul (uinv x) x = uone
    simp only [umul, uinv, uone, U.mk.injEq]
    ring_nf <;> simp

def coords : U K ≃ K × K × K × K × K × K where
  toFun x := ⟨x.a,x.b,x.c,x.d,x.e,x.f⟩
  invFun x := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2⟩
  left_inv x := by cases x; rfl
  right_inv x := by rcases x with ⟨a,b,c,d,e,f⟩; rfl

def s (i : Fin 3) (t : K) : U K :=
  ⟨if i = 0 then t else 0, if i = 1 then t else 0, if i = 2 then t else 0, 0,0,0⟩

lemma sdiv (i : Fin 3) (t u : K) : s i t / s i u = s i (t-u) := by
  rw [div_eq_mul_inv]
  change umul (s i t) (uinv (s i u)) = _
  fin_cases i <;> simp [s, umul, uinv, sub_eq_add_neg]

lemma center_coords (x : U K)
    (h : ∀ i : Fin 3, ∃ t : K, t ≠ 0 ∧ s i t * x = x * s i t) :
    x.a = 0 ∧ x.b = 0 ∧ x.c = 0 ∧ x.d = 0 ∧ x.e = 0 := by
  obtain ⟨t, ht, he⟩ := h 0
  obtain ⟨u, hu, he'⟩ := h 1
  obtain ⟨v, hv, he''⟩ := h 2
  change umul (s 0 t) x = umul x (s 0 t) at he
  change umul (s 1 u) x = umul x (s 1 u) at he'
  change umul (s 2 v) x = umul x (s 2 v) at he''
  have hbd : t*x.b = 0 := by
    simpa [umul,s] using congrArg U.d he
  have hef : t*x.e = 0 := by
    simpa [umul,s] using congrArg U.f he
  have had : x.a*u = 0 := by
    simpa [umul,s] using (congrArg U.d he').symm
  have hce : u*x.c = 0 := by
    simpa [umul,s] using congrArg U.e he'
  have hdf : x.d*v = 0 := by
    simpa [umul,s] using (congrArg U.f he'').symm
  exact ⟨(mul_eq_zero.mp had).resolve_right hu, (mul_eq_zero.mp hbd).resolve_left ht,
    (mul_eq_zero.mp hce).resolve_left hu, (mul_eq_zero.mp hdf).resolve_right hv,
    (mul_eq_zero.mp hef).resolve_left ht⟩

lemma central (x : U K) (h : x.a = 0 ∧ x.b = 0 ∧ x.c = 0 ∧ x.d = 0 ∧ x.e = 0) :
    x ∈ center (U K) := by
  apply mem_center_iff.mpr
  intro y
  change umul y x = umul x y
  rcases h with ⟨ha,hb,hc,hd,he⟩
  simp [umul,ha,hb,hc,hd,he,add_comm]

lemma quotient_card {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hpG : IsPGroup p G) (M : Subgroup G) (hM : IsCoatom M) [M.Normal] :
    Nat.card (G ⧸ M) = p := by
  obtain ⟨n, hn⟩ := (hpG.to_quotient M).exists_card_eq
  have hn0 : n ≠ 0 := by
    intro h
    apply hM.ne_top
    apply Subgroup.index_eq_one.mp
    simpa [Subgroup.index,h] using hn
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ M) p
    (by rw [hn]; exact dvd_pow_self p hn0)
  have htop : zpowers g = ⊤ := by
    have hle : M ≤ (zpowers g).comap (QuotientGroup.mk' M) := by
      intro x hx
      change QuotientGroup.mk' M x ∈ zpowers g
      have he : QuotientGroup.mk' M x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
      rw [he]
      exact one_mem _
    rcases hM.le_iff.mp hle with ht | he
    · apply comap_injective (QuotientGroup.mk'_surjective M)
      simpa using ht
    · have hb : zpowers g = ⊥ := by
        apply comap_injective (QuotientGroup.mk'_surjective M)
        simpa using he
      have hg1 : g = 1 := zpowers_eq_bot.mp hb
      have : p = 1 := by simpa [hg1] using hg.symm
      exact False.elim ((Fact.out : p.Prime).ne_one this)
  exact (orderOf_eq_card_of_zpowers_eq_top htop).symm.trans hg

lemma commutator_de (t : K) :
    ⁅(U.mk 0 0 0 t 0 0 : U K), (s 2 1 : U K)⁆ = U.mk 0 0 0 0 0 t := by
  rw [commutatorElement_def]
  change umul (umul (umul (U.mk 0 0 0 t 0 0) (s 2 1))
    (uinv (U.mk 0 0 0 t 0 0))) (uinv (s 2 1)) = _
  simp [umul,uinv,s]

lemma commutator_ab : ⁅(s 0 1 : U K), (s 1 1 : U K)⁆ = U.mk 0 0 0 1 0 0 := by
  rw [commutatorElement_def]
  change umul (umul (umul (s 0 1) (s 1 1)) (uinv (s 0 1))) (uinv (s 1 1)) = _
  simp [umul,uinv,s]

end OMA.P_mo_131045

open OMA.P_mo_131045 Subgroup Group

theorem OMA.solution : type_of% @OMA.S_mo_131045.main := by
  refine ⟨criterion, ?_⟩
  intro p hp
  letI : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p 2
  have hc : Nat.card K = p ^ 2 := GaloisField.card p 2 (by decide)
  letI : Finite (U K) := Finite.of_injective (coords : U K ≃ _) coords.injective
  have hP : IsPGroup p (U K) := by
    apply IsPGroup.of_card (n := 12)
    rw [Nat.card_congr coords, Nat.card_prod, Nat.card_prod, Nat.card_prod,
      Nat.card_prod, Nat.card_prod, hc]
    ring
  letI : IsNilpotent (U K) := hP.isNilpotent
  refine ⟨U K, inferInstance, inferInstance, hP, ?_, (criterion _).mpr ⟨?_, ?_⟩⟩
  · by_contra hn
    have hb := Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr (Nat.le_of_not_gt hn)
    have h1 : ⁅(s 0 1 : U K), (s 1 1 : U K)⁆ ∈ (⊤ : Subgroup (U K)).lowerCentralSeries 1 :=
      commutator_mem_commutator (mem_top _) (mem_top _)
    have h2 : ⁅(⁅(s 0 1 : U K), (s 1 1 : U K)⁆), (s 2 1 : U K)⁆ ∈ (⊤ : Subgroup (U K)).lowerCentralSeries 2 :=
      commutator_mem_commutator h1 (mem_top _)
    rw [hb, mem_bot, commutator_ab, commutator_de] at h2
    exact one_ne_zero (congrArg U.f h2)
  · intro M hM x hx
    letI : M.Normal := Group.normalizerCondition_of_isNilpotent.normal_of_coatom M hM
    have hq := quotient_card hP M hM
    letI : IsCyclic ((U K) ⧸ M) := isCyclic_of_prime_card hq
    have h := center_coords x (fun i => ⟨1, one_ne_zero, mem_center_iff.mp hx _⟩)
    have heq : x = U.mk 0 0 0 0 0 x.f := by
      cases x
      simpa using h
    rw [heq, ← commutator_de]
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' M _ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm' _ _
  · intro x hx hM
    let M := centralizer ({x} : Set (U K))
    change IsCoatom M at hM
    letI : M.Normal := Group.normalizerCondition_of_isNilpotent.normal_of_coatom M hM
    have hq := quotient_card hP M hM
    apply hx
    apply central x
    apply center_coords x
    intro i
    have hn : ¬ Function.Injective (fun t : K => (s i t : (U K) ⧸ M)) := by
      intro hi
      have hle := Nat.card_le_card_of_injective _ hi
      rw [hc,hq] at hle
      nlinarith [hp.two_le]
    obtain ⟨t,u,he,htu⟩ := Function.not_injective_iff.mp hn
    have hm := QuotientGroup.eq_iff_div_mem.mp he
    rw [sdiv] at hm
    exact ⟨t-u, sub_ne_zero.mpr htu, mem_centralizer_singleton_iff.mp hm⟩
