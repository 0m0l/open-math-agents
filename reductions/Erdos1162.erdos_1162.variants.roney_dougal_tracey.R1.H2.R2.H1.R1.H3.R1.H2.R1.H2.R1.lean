import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R1_H2_R1

-- Reduction Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H1.R1.H3.R1.H2.R1 of step Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2
-- Credit: @Qwert-ly

namespace OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1

open scoped Classical

lemma factorization_three_factorial_rec (n : ℕ) :
    (n.factorial).factorization 3 = n / 3 + ((n / 3).factorial).factorization 3 := by
  rw [Nat.factorization_def _ Nat.prime_three, Nat.factorization_def _ Nat.prime_three]
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let b := Nat.log 3 n + 2
  have hb1 : Nat.log 3 n < b := by omega
  have hb2 : Nat.log 3 (n / 3) < b - 1 := by
    by_cases hn : n < 3
    · rw [Nat.div_eq_of_lt hn]; simp [b]
    · have : Nat.log 3 (n / 3) + 1 = Nat.log 3 n := by
        rw [Nat.log_div_base]
        have : 1 ≤ Nat.log 3 n := Nat.le_log_of_pow_le (by decide) (by simpa using (not_lt.mp hn))
        omega
      omega
  rw [padicValNat_factorial hb1, padicValNat_factorial hb2]
  have hsplit : Finset.Ico 1 b = insert 1 (Finset.Ico 2 b) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), pow_one]
  congr 1
  let f : ℕ ↪ ℕ := ⟨fun k => k + 1, fun _ _ h => Nat.add_right_cancel h⟩
  have hshift : Finset.Ico 2 b = (Finset.Ico 1 (b - 1)).map f := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_map]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨k - 1, ⟨by omega, by omega⟩, by change k - 1 + 1 = k; omega⟩
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩; change 2 ≤ j + 1 ∧ j + 1 < b; omega
  rw [hshift, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  change n / 3 ^ (j + 1) = (n / 3) / 3 ^ j
  rw [pow_succ', Nat.div_div_eq_div_mul]

lemma factorization_three_factorial_le (n : ℕ) :
    (n.factorial).factorization 3 ≤ n / 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 3
    · have hndvd : ¬ 3 ∣ n.factorial := fun hd => by
        have := Nat.prime_three.dvd_factorial.mp hd
        omega
      rw [Nat.factorization_eq_zero_of_not_dvd hndvd]
      omega
    · rw [factorization_three_factorial_rec n]
      have hlt : n / 3 < n := Nat.div_lt_self (by omega) (by decide)
      have hrec := ih (n / 3) hlt
      omega

lemma card_sylow_three_le (n : ℕ) (D : Sylow 3 (Equiv.Perm (Fin n))) :
    Nat.card D ≤ 3 ^ (n / 2) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h1 := D.card_eq_multiplicity
  rw [Nat.card_eq_fintype_card (α := Equiv.Perm (Fin n)), Fintype.card_perm, Fintype.card_fin] at h1
  rw [h1]
  exact Nat.pow_le_pow_right (by decide) (factorization_three_factorial_le n)

lemma goursat_fiber_le {G1 G2 : Type*} [Group G1] [Group G2] [Finite G1] [Finite G2]
    (N1 : Subgroup G1) (T : Subgroup G2) (k : ℕ)
    (hgen : ∃ S : Finset T, S.card ≤ k ∧ Subgroup.closure (S : Set T) = ⊤) :
    Nat.card {R : Subgroup (G1 × G2) //
        R.map (MonoidHom.snd G1 G2) = T ∧ R.comap (MonoidHom.inl G1 G2) = N1} ≤
      (Nat.card G1) ^ k := by
  obtain ⟨S, hScard, hSgen⟩ := hgen
  let Fib := {R : Subgroup (G1 × G2) //
      R.map (MonoidHom.snd G1 G2) = T ∧ R.comap (MonoidHom.inl G1 G2) = N1}
  let rel : Setoid G1 :=
    { r := fun a b => a⁻¹ * b ∈ N1
      iseqv :=
        { refl := fun a => by simp
          symm := fun {a b} h => by have := N1.inv_mem h; simpa [mul_inv_rev] using this
          trans := fun {a b c} h1 h2 => by have := N1.mul_mem h1 h2; simpa [mul_assoc] using this } }
  have hlift_ex : ∀ (R : Fib) (s : S), ∃ a : G1, (a, s.1.1) ∈ R.1 := by
    intro R s
    have hsT : s.1.1 ∈ R.1.map (MonoidHom.snd G1 G2) := by rw [R.2.1]; exact s.1.2
    rcases hsT with ⟨⟨a, b⟩, hab, rfl⟩
    exact ⟨a, hab⟩
  let liftVal (R : Fib) (s : S) : G1 := Classical.choose (hlift_ex R s)
  have hlift_mem : ∀ (R : Fib) (s : S), (liftVal R s, s.1.1) ∈ R.1 :=
    fun R s => Classical.choose_spec (hlift_ex R s)
  let ψ : Fib → (S → Quotient rel) := fun R s => Quotient.mk rel (liftVal R s)
  have hψ_inj : Function.Injective ψ := by
    intro R1 R2 heq
    have hle : ∀ (A B : Fib),
        (∀ s : S, Quotient.mk rel (liftVal A s) = Quotient.mk rel (liftVal B s)) → A.1 ≤ B.1 := by
      intro A B hcos
      have hgen_in_B : ∀ s : S, (liftVal A s, s.1.1) ∈ B.1 := by
        intro s
        have hrel : (liftVal A s)⁻¹ * liftVal B s ∈ N1 := Quotient.exact (hcos s)
        have hrel' : (liftVal B s)⁻¹ * liftVal A s ∈ N1 := by
          have := N1.inv_mem hrel; simpa [mul_inv_rev] using this
        have hmemN : ((liftVal B s)⁻¹ * liftVal A s, (1 : G2)) ∈ B.1 := by
          change (liftVal B s)⁻¹ * liftVal A s ∈ B.1.comap (MonoidHom.inl G1 G2)
          rw [B.2.2]
          exact hrel'
        have hprod := B.1.mul_mem (hlift_mem B s) hmemN
        simpa [Prod.mk_mul_mk, mul_assoc] using hprod
      rintro ⟨x, t⟩ hxt
      have htT : t ∈ T := by rw [← A.2.1]; exact ⟨(x, t), hxt, rfl⟩
      let L : Subgroup T :=
        { carrier := {u | ∃ y : G1, (y, u.1) ∈ A.1 ⊓ B.1}
          one_mem' := ⟨1, A.1.one_mem, B.1.one_mem⟩
          mul_mem' := by
            rintro _ _ ⟨y1, hy1A, hy1B⟩ ⟨y2, hy2A, hy2B⟩
            exact ⟨y1 * y2, A.1.mul_mem hy1A hy2A, B.1.mul_mem hy1B hy2B⟩
          inv_mem' := by
            rintro _ ⟨y, hyA, hyB⟩
            exact ⟨y⁻¹, A.1.inv_mem hyA, B.1.inv_mem hyB⟩ }
      have hS_le_L : (S : Set T) ⊆ L := fun s hs =>
        ⟨liftVal A ⟨s, hs⟩, hlift_mem A ⟨s, hs⟩, hgen_in_B ⟨s, hs⟩⟩
      have hL_top : L = ⊤ := top_unique (hSgen ▸ (Subgroup.closure_le L).mpr hS_le_L)
      have htL : (⟨t, htT⟩ : T) ∈ L := by rw [hL_top]; exact Subgroup.mem_top _
      obtain ⟨y, hyA, hyB⟩ := htL
      have hdiff_A : (y⁻¹ * x, (1 : G2)) ∈ A.1 := by
        have := A.1.mul_mem (A.1.inv_mem hyA) hxt
        simpa [Prod.mk_mul_mk] using this
      have hyx_N1 : y⁻¹ * x ∈ N1 := by
        rw [← A.2.2]; exact hdiff_A
      have hdiff_B : (y⁻¹ * x, (1 : G2)) ∈ B.1 := by
        change y⁻¹ * x ∈ B.1.comap (MonoidHom.inl G1 G2)
        rw [B.2.2]; exact hyx_N1
      have hprod := B.1.mul_mem hyB hdiff_B
      simpa [Prod.mk_mul_mk, mul_assoc] using hprod
    exact Subtype.ext (le_antisymm
      (hle R1 R2 (fun s => congrFun heq s))
      (hle R2 R1 (fun s => (congrFun heq s).symm)))
  have hcard_Q : Nat.card (Quotient rel) ≤ Nat.card G1 :=
    Nat.card_le_card_of_surjective (Quotient.mk rel) Quotient.mk_surjective
  have hfinQ : Finite (Quotient rel) := Finite.of_surjective (Quotient.mk rel) Quotient.mk_surjective
  let _ := Fintype.ofFinite (Quotient rel)
  let _ := Fintype.ofFinite G1
  have hcard_fun : Nat.card (S → Quotient rel) = (Nat.card (Quotient rel)) ^ S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, ← Nat.card_eq_fintype_card]
  calc Nat.card Fib ≤ Nat.card (S → Quotient rel) := Nat.card_le_card_of_injective ψ hψ_inj
    _ = (Nat.card (Quotient rel)) ^ S.card := hcard_fun
    _ ≤ (Nat.card G1) ^ S.card := Nat.pow_le_pow_left hcard_Q S.card
    _ ≤ (Nat.card G1) ^ k := by
        by_cases hc : Nat.card G1 = 0
        · have hpos : 0 < Nat.card G1 := Nat.card_pos
          omega
        · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hc) hScard

lemma card_subgroups_gen_le {G : Type*} [Group G] [Finite G] (P : Subgroup G → Prop) (k : ℕ)
    (hgen : ∀ T : Subgroup G, P T → ∃ S : Finset T, S.card ≤ k ∧ Subgroup.closure (S : Set T) = ⊤) :
    Nat.card {T : Subgroup G // P T} ≤ (Nat.card G) ^ k := by
  let Dom := {T : Subgroup G // P T}
  let pickS (T : Dom) : Finset T.1 := Classical.choose (hgen T.1 T.2)
  have hpick_card : ∀ T : Dom, (pickS T).card ≤ k :=
    fun T => (Classical.choose_spec (hgen T.1 T.2)).1
  have hpick_gen : ∀ T : Dom, Subgroup.closure ((pickS T : Set T.1)) = ⊤ :=
    fun T => (Classical.choose_spec (hgen T.1 T.2)).2
  let enc (T : Dom) : Fin k → G := fun i =>
    if hi : i.val < (pickS T).card then ((pickS T).equivFin.symm ⟨i.val, hi⟩).1.1 else 1
  have hcl_eq : ∀ T : Dom, Subgroup.closure (Set.range (enc T)) = T.1 := by
    intro T
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      dsimp only [enc]
      split_ifs with hi
      · exact ((pickS T).equivFin.symm ⟨i.val, hi⟩).1.2
      · exact T.1.one_mem
    · intro x hx
      have hx_top : (⟨x, hx⟩ : T.1) ∈ Subgroup.closure ((pickS T : Set T.1)) :=
        hpick_gen T ▸ Subgroup.mem_top _
      have hmap := Subgroup.mem_map_of_mem T.1.subtype hx_top
      rw [MonoidHom.map_closure] at hmap
      refine Subgroup.closure_mono ?_ hmap
      rintro _ ⟨s, hs, rfl⟩
      let idx := (pickS T).equivFin ⟨s, hs⟩
      have hidx_lt : idx.val < k := lt_of_lt_of_le idx.isLt (hpick_card T)
      refine ⟨⟨idx.val, hidx_lt⟩, ?_⟩
      dsimp only [enc]
      rw [dif_pos idx.isLt]
      have heq : (pickS T).equivFin.symm ⟨idx.val, idx.isLt⟩ = ⟨s, hs⟩ := by
        simpa [idx] using (pickS T).equivFin.symm_apply_apply ⟨s, hs⟩
      exact congrArg (fun z : {y : T.1 // y ∈ pickS T} => z.1.1) heq
  have henc_inj : Function.Injective enc := by
    intro T1 T2 h
    apply Subtype.ext
    rw [← hcl_eq T1, ← hcl_eq T2, h]
  let _ := Fintype.ofFinite G
  have hcard_fun : Nat.card (Fin k → G) = (Nat.card G) ^ k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card]
  exact hcard_fun ▸ Nat.card_le_card_of_injective enc henc_inj

lemma perm_inv_mem_of_maps_to {m : ℕ} (S : Finset (Fin m)) (g : Equiv.Perm (Fin m))
    (hg : ∀ x ∈ S, g x ∈ S) :
    (∀ y ∈ S, g⁻¹ y ∈ S) ∧ (∀ x ∉ S, g x ∉ S) ∧ (∀ y ∉ S, g⁻¹ y ∉ S) := by
  have himg_sub : S.image g ⊆ S := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact hg x hx
  have himg_eq : S.image g = S :=
    Finset.eq_of_subset_of_card_le himg_sub (by rw [Finset.card_image_of_injective S g.injective])
  have hinv : ∀ y ∈ S, g⁻¹ y ∈ S := by
    intro y hy
    rw [← himg_eq] at hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    simpa using hx
  refine ⟨hinv, ?_, ?_⟩
  · intro x hx hgx
    exact hx (by simpa using hinv (g x) hgx)
  · intro y hy hgy
    exact hy (by simpa using hg (g⁻¹ y) hgy)

lemma isPGroup_range_hom {p : ℕ} {G H : Type*} [Group G] [Group H]
    (hG : IsPGroup p G) (f : G →* H) : IsPGroup p f.range := by
  rintro ⟨_, g, rfl⟩
  obtain ⟨k, hk⟩ := hG g
  exact ⟨k, Subtype.ext (by simp [← map_pow, hk])⟩

lemma subset_fiber_bound {m C : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hH1 : ∀ n : ℕ, ∀ T : Subgroup (Equiv.Perm (Fin n)), IsPGroup 3 T →
      (∀ x : Fin n, C ≤ Nat.card (MulAction.orbit T x)) →
      ∃ S : Finset T, S.card ≤ n / 18 ∧ Subgroup.closure (S : Set T) = ⊤)
    (hH2 : ∀ n : ℕ, ∀ D : Sylow 3 (Equiv.Perm (Fin n)),
      (Nat.card {H : Subgroup D // ∀ x : Fin n,
        Nat.card (MulAction.orbit (H.map D.toSubgroup.subtype) x) < C} : ℝ) ≤
        (3 : ℝ) ^ ((n : ℝ) ^ 2 / 36) * (2 : ℝ) ^ (τ * (n : ℝ) * Real.logb 2 (max (n : ℝ) 2)))
    (hm : 3 ≤ m) (Q : Sylow 3 (Equiv.Perm (Fin m))) (S1 : Finset (Fin m)) :
    (Nat.card {P : Subgroup Q //
      (Finset.univ.filter fun x : Fin m =>
        Nat.card (MulAction.orbit (P.map Q.toSubgroup.subtype) x) < C) = S1} : ℝ) ≤
      (3 : ℝ) ^ ((m : ℝ) ^ 2 / 36) * (2 : ℝ) ^ (τ * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let S2 : Finset (Fin m) := S1ᶜ
  set d1 := S1.card
  set d2 := S2.card
  have hd_sum : d1 + d2 = m := by
    dsimp [d1, d2, S2]
    simpa using Finset.card_add_card_compl S1
  let e1 : {x : Fin m // x ∈ S1} ≃ Fin d1 := S1.equivFin
  let e2 : {x : Fin m // x ∈ S2} ≃ Fin d2 := S2.equivFin
  let QS : Subgroup (Equiv.Perm (Fin m)) :=
    { carrier := {g | g ∈ Q.toSubgroup ∧ ∀ x ∈ S1, g x ∈ S1}
      one_mem' := ⟨Q.toSubgroup.one_mem, fun _ hx => hx⟩
      mul_mem' := fun {a b} ha hb => ⟨Q.toSubgroup.mul_mem ha.1 hb.1,
        fun x hx => ha.2 (b x) (hb.2 x hx)⟩
      inv_mem' := fun {a} ha => ⟨Q.toSubgroup.inv_mem ha.1,
        (perm_inv_mem_of_maps_to S1 a ha.2).1⟩ }
  have hQS_pg : IsPGroup 3 QS := by
    intro ⟨g, hg⟩
    obtain ⟨k, hk⟩ := Q.isPGroup' ⟨g, hg.1⟩
    exact ⟨k, Subtype.ext (by simpa using congrArg Subtype.val hk)⟩
  have hQS_S2 : ∀ g : QS, ∀ x ∈ S2, g.1 x ∈ S2 ∧ g.1⁻¹ x ∈ S2 := by
    intro g x hx
    have hx' : x ∉ S1 := Finset.mem_compl.mp hx
    obtain ⟨_, h2, h3⟩ := perm_inv_mem_of_maps_to S1 g.1 g.2.2
    exact ⟨Finset.mem_compl.mpr (h2 x hx'), Finset.mem_compl.mpr (h3 x hx')⟩
  let res1 : QS →* Equiv.Perm (Fin d1) :=
    { toFun := fun g =>
        { toFun := fun u => e1 ⟨g.1 (e1.symm u).1, g.2.2 _ (e1.symm u).2⟩
          invFun := fun u => e1 ⟨g.1⁻¹ (e1.symm u).1, (perm_inv_mem_of_maps_to S1 g.1 g.2.2).1 _ (e1.symm u).2⟩
          left_inv := fun u => by simp
          right_inv := fun u => by simp }
      map_one' := by ext u; simp
      map_mul' := fun g1 g2 => by ext u; simp }
  let res2 : QS →* Equiv.Perm (Fin d2) :=
    { toFun := fun g =>
        { toFun := fun v => e2 ⟨g.1 (e2.symm v).1, (hQS_S2 g _ (e2.symm v).2).1⟩
          invFun := fun v => e2 ⟨g.1⁻¹ (e2.symm v).1, (hQS_S2 g _ (e2.symm v).2).2⟩
          left_inv := fun v => by simp
          right_inv := fun v => by simp }
      map_one' := by ext v; simp
      map_mul' := fun g1 g2 => by ext v; simp }
  obtain ⟨D1, hD1⟩ := (isPGroup_range_hom hQS_pg res1).exists_le_sylow
  obtain ⟨D2, hD2⟩ := (isPGroup_range_hom hQS_pg res2).exists_le_sylow
  let ι : QS →* D1 × D2 :=
    { toFun := fun g => (⟨res1 g, hD1 ⟨g, rfl⟩⟩, ⟨res2 g, hD2 ⟨g, rfl⟩⟩)
      map_one' := by ext <;> simp
      map_mul' := fun g1 g2 => by ext <;> simp }
  have hι_inj : Function.Injective ι := by
    intro g1 g2 heq
    have h1 : res1 g1 = res1 g2 := congrArg (fun p : D1 × D2 => p.1.1) heq
    have h2 : res2 g1 = res2 g2 := congrArg (fun p : D1 × D2 => p.2.1) heq
    apply Subtype.ext
    ext x
    by_cases hx : x ∈ S1
    · have hu := Equiv.Perm.congr_fun h1 (e1 ⟨x, hx⟩)
      have hinj := e1.injective hu
      simpa using congrArg (fun z : {y : Fin m // y ∈ S1} => z.1.val) hinj
    · have hx2 : x ∈ S2 := Finset.mem_compl.mpr hx
      have hv := Equiv.Perm.congr_fun h2 (e2 ⟨x, hx2⟩)
      have hinj := e2.injective hv
      simpa using congrArg (fun z : {y : Fin m // y ∈ S2} => z.1.val) hinj
  let DomP := {P : Subgroup Q //
    (Finset.univ.filter fun x : Fin m =>
      Nat.card (MulAction.orbit (P.map Q.toSubgroup.subtype) x) < C) = S1}
  let GoodN1 (N1 : Subgroup D1) : Prop :=
    ∀ u : Fin d1, Nat.card (MulAction.orbit (N1.map D1.toSubgroup.subtype) u) < C
  let GoodT (T : Subgroup D2) : Prop :=
    ∀ v : Fin d2, C ≤ Nat.card (MulAction.orbit (T.map D2.toSubgroup.subtype) v)
  let ValidR := {R : Subgroup (D1 × D2) //
    GoodN1 (R.comap (MonoidHom.inl D1 D2)) ∧ GoodT (R.map (MonoidHom.snd D1 D2))}
  have hP_le_QS : ∀ P : DomP, P.1.map Q.toSubgroup.subtype ≤ QS := by
    intro P
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨q.2, fun x hx => ?_⟩
    rw [← P.2] at hx ⊢
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    let gP : P.1.map Q.toSubgroup.subtype := ⟨q.1, ⟨q, hq, rfl⟩⟩
    have horb_eq : MulAction.orbit (P.1.map Q.toSubgroup.subtype) (q.1 x) =
        MulAction.orbit (P.1.map Q.toSubgroup.subtype) x :=
      MulAction.orbit_eq_iff.mpr ⟨gP, rfl⟩
    change Nat.card (MulAction.orbit (P.1.map Q.toSubgroup.subtype) (q.1 x)) < C
    rwa [horb_eq]
  let toValidR : DomP → ValidR := fun P =>
    let R : Subgroup (D1 × D2) := (((P.1.map Q.toSubgroup.subtype).subgroupOf QS).map ι)
    ⟨R, by
      refine ⟨fun u => ?_, fun v => ?_⟩
      · set x : Fin m := (e1.symm u).1
        have hxS1 : x ∈ S1 := (e1.symm u).2
        have hx_lt : Nat.card (MulAction.orbit (P.1.map Q.toSubgroup.subtype) x) < C := by
          rw [← P.2] at hxS1
          exact (Finset.mem_filter.mp hxS1).2
        let f_orb : MulAction.orbit ((R.comap (MonoidHom.inl D1 D2)).map D1.toSubgroup.subtype) u →
            MulAction.orbit (P.1.map Q.toSubgroup.subtype) x := fun z =>
          ⟨(e1.symm z.1).1, by
            rcases z.2 with ⟨⟨_, ⟨d, hd, rfl⟩⟩, hz_eq⟩
            have hz_u : d.1 u = z.1 := hz_eq
            change (d, (1 : D2)) ∈ R at hd
            rcases hd with ⟨g, hgP, hgι⟩
            have hd_eq : res1 g = d.1 := congrArg (fun p : D1 × D2 => p.1.1) hgι
            have hg_mem : g.1 ∈ P.1.map Q.toSubgroup.subtype := hgP
            refine ⟨⟨g.1, hg_mem⟩, ?_⟩
            have hval : z.1 = e1 ⟨g.1 x, g.2.2 x hxS1⟩ := by
              rw [← hz_u, ← hd_eq]; simp [res1, x]
            change g.1 x = (e1.symm z.1).1
            rw [hval, e1.symm_apply_apply]⟩
        have hf_inj : Function.Injective f_orb := by
          intro z1 z2 hz
          have h1 : (f_orb z1).1 = (f_orb z2).1 := congrArg Subtype.val hz
          have h2 : e1.symm z1.1 = e1.symm z2.1 := Subtype.ext h1
          exact Subtype.ext (e1.symm.injective h2)
        exact lt_of_le_of_lt (Nat.card_le_card_of_injective f_orb hf_inj) hx_lt
      · set y : Fin m := (e2.symm v).1
        have hyS2 : y ∈ S2 := (e2.symm v).2
        have hy_not_S1 : y ∉ S1 := Finset.mem_compl.mp hyS2
        have hy_ge : C ≤ Nat.card (MulAction.orbit (P.1.map Q.toSubgroup.subtype) y) := by
          by_contra! hlt
          apply hy_not_S1
          rw [← P.2]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        let g_orb : MulAction.orbit (P.1.map Q.toSubgroup.subtype) y →
            MulAction.orbit ((R.map (MonoidHom.snd D1 D2)).map D2.toSubgroup.subtype) v := fun z =>
          have hz_mem : ∃ g ∈ P.1.map Q.toSubgroup.subtype, g y = z.1 := by
            rcases z.2 with ⟨g, hg_eq⟩
            exact ⟨g.1, g.2, hg_eq⟩
          let g0 := Classical.choose hz_mem
          have hg0_P : g0 ∈ P.1.map Q.toSubgroup.subtype := (Classical.choose_spec hz_mem).1
          have hg0_eq : g0 y = z.1 := (Classical.choose_spec hz_mem).2
          have hg0_QS : g0 ∈ QS := hP_le_QS P hg0_P
          have hzS2 : z.1 ∈ S2 := by
            rw [← hg0_eq]
            exact (hQS_S2 ⟨g0, hg0_QS⟩ y hyS2).1
          ⟨e2 ⟨z.1, hzS2⟩, by
            let gQS : QS := ⟨g0, hg0_QS⟩
            have hmemR : ι gQS ∈ R := ⟨gQS, hg0_P, rfl⟩
            have hmemT : (ι gQS).2 ∈ R.map (MonoidHom.snd D1 D2) := ⟨ι gQS, hmemR, rfl⟩
            refine ⟨⟨(ι gQS).2.1, ⟨(ι gQS).2, hmemT, rfl⟩⟩, ?_⟩
            change e2 ⟨gQS.1 (e2.symm v).1, (hQS_S2 gQS _ (e2.symm v).2).1⟩ = e2 ⟨z.1, hzS2⟩
            apply congrArg e2
            apply Subtype.ext
            exact hg0_eq⟩
        have hg_inj : Function.Injective g_orb := by
          intro z1 z2 hz
          have h1 : (g_orb z1).1 = (g_orb z2).1 := congrArg Subtype.val hz
          have h2 := e2.injective h1
          have h3 : z1.1 = z2.1 := congrArg (fun a : {x : Fin m // x ∈ S2} => a.1) h2
          exact Subtype.ext h3
        exact le_trans hy_ge (Nat.card_le_card_of_injective g_orb hg_inj)⟩
  have htoValidR_inj : Function.Injective toValidR := by
    intro P1 P2 heq
    have hR : ((P1.1.map Q.toSubgroup.subtype).subgroupOf QS).map ι =
        ((P2.1.map Q.toSubgroup.subtype).subgroupOf QS).map ι := congrArg Subtype.val heq
    have hsub : (P1.1.map Q.toSubgroup.subtype).subgroupOf QS =
        (P2.1.map Q.toSubgroup.subtype).subgroupOf QS := by
      ext g
      constructor
      · intro hg
        have : ι g ∈ ((P2.1.map Q.toSubgroup.subtype).subgroupOf QS).map ι := hR ▸ ⟨g, hg, rfl⟩
        rcases this with ⟨g', hg', hgeq⟩
        exact hι_inj hgeq ▸ hg'
      · intro hg
        have : ι g ∈ ((P1.1.map Q.toSubgroup.subtype).subgroupOf QS).map ι := hR.symm ▸ ⟨g, hg, rfl⟩
        rcases this with ⟨g', hg', hgeq⟩
        exact hι_inj hgeq ▸ hg'
    have hmap : P1.1.map Q.toSubgroup.subtype = P2.1.map Q.toSubgroup.subtype := by
      have hA := congrArg (Subgroup.map QS.subtype) hsub
      simpa [Subgroup.map_subgroupOf_eq_of_le (hP_le_QS P1),
        Subgroup.map_subgroupOf_eq_of_le (hP_le_QS P2)] using hA
    apply Subtype.ext
    ext q
    have h1 : q.1 ∈ P1.1.map Q.toSubgroup.subtype ↔ q ∈ P1.1 :=
      ⟨fun ⟨y, hy, hyq⟩ => (Subtype.ext hyq) ▸ hy, fun hy => ⟨q, hy, rfl⟩⟩
    have h2 : q.1 ∈ P2.1.map Q.toSubgroup.subtype ↔ q ∈ P2.1 :=
      ⟨fun ⟨y, hy, hyq⟩ => (Subtype.ext hyq) ▸ hy, fun hy => ⟨q, hy, rfl⟩⟩
    rw [← h1, hmap, h2]
  -- Count ValidR by projecting to {N1 // GoodN1 N1} × {T // GoodT T}
  have hT_gen : ∀ T : Subgroup D2, GoodT T →
      ∃ S : Finset T, S.card ≤ d2 / 18 ∧ Subgroup.closure (S : Set T) = ⊤ := by
    intro T hT
    let Tperm : Subgroup (Equiv.Perm (Fin d2)) := T.map D2.toSubgroup.subtype
    have hTperm_pg : IsPGroup 3 Tperm := by
      intro ⟨g, hg⟩
      rcases hg with ⟨q, -, rfl⟩
      obtain ⟨k, hk⟩ := D2.isPGroup' q
      exact ⟨k, Subtype.ext (by simpa using congrArg Subtype.val hk)⟩
    obtain ⟨S', hS'_card, hS'_gen⟩ := hH1 d2 Tperm hTperm_pg hT
    have hinv_ex : ∀ z : Tperm, ∃ q : T, q.1.1 = z.1 := by
      intro z
      rcases z.2 with ⟨q, hqT, hqz⟩
      exact ⟨⟨q, hqT⟩, hqz⟩
    let eT : T ≃* Tperm :=
      { toFun := fun q => ⟨q.1.1, ⟨q.1, q.2, rfl⟩⟩
        invFun := fun z => Classical.choose (hinv_ex z)
        left_inv := fun q => by
          have := Classical.choose_spec (hinv_ex ⟨q.1.1, ⟨q.1, q.2, rfl⟩⟩)
          exact Subtype.ext (Subtype.ext this)
        right_inv := fun z => Subtype.ext (Classical.choose_spec (hinv_ex z))
        map_mul' := fun _ _ => rfl }
    refine ⟨S'.image eT.symm, le_trans Finset.card_image_le hS'_card, ?_⟩
    rw [eq_top_iff]
    intro q _
    have hmem : eT q ∈ Subgroup.closure (S' : Set Tperm) := hS'_gen ▸ Subgroup.mem_top _
    have hmap := Subgroup.mem_map_of_mem eT.symm.toMonoidHom hmem
    rw [MonoidHom.map_closure, MulEquiv.coe_toMonoidHom, ← Finset.coe_image] at hmap
    simpa using hmap
  have hfinR : Finite (Subgroup (D1 × D2)) :=
    Finite.of_injective (fun R : Subgroup (D1 × D2) => (R : Set (D1 × D2))) SetLike.coe_injective
  have hfinD1 : Finite (Subgroup D1) :=
    Finite.of_injective (fun H : Subgroup D1 => (H : Set D1)) SetLike.coe_injective
  have hfinD2 : Finite (Subgroup D2) :=
    Finite.of_injective (fun H : Subgroup D2 => (H : Set D2)) SetLike.coe_injective
  let TypeN := {N1 : Subgroup D1 // GoodN1 N1}
  let TypeT := {T : Subgroup D2 // GoodT T}
  let _ := Fintype.ofFinite ValidR
  let _ := Fintype.ofFinite TypeN
  let _ := Fintype.ofFinite TypeT
  have hValidR_le : Nat.card ValidR ≤
      Nat.card TypeN * Nat.card TypeT * (Nat.card D1) ^ (d2 / 18) := by
    let projNT : ValidR → TypeN × TypeT := fun R =>
      (⟨R.1.comap (MonoidHom.inl D1 D2), R.2.1⟩, ⟨R.1.map (MonoidHom.snd D1 D2), R.2.2⟩)
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset ValidR))
      (t := (Finset.univ : Finset (TypeN × TypeT)))
      (f := projNT) (fun _ _ => Finset.mem_univ _)
    rw [hfib]
    have hfib_le : ∀ p : TypeN × TypeT,
        (Finset.univ.filter fun R : ValidR => projNT R = p).card ≤ (Nat.card D1) ^ (d2 / 18) := by
      intro ⟨N1, T⟩
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      let f_emb : {R : ValidR // projNT R = (N1, T)} →
          {R : Subgroup (D1 × D2) //
            R.map (MonoidHom.snd D1 D2) = T.1 ∧ R.comap (MonoidHom.inl D1 D2) = N1.1} :=
        fun x => ⟨x.1.1,
          congrArg (fun q : TypeN × TypeT => q.2.1) x.2,
          congrArg (fun q : TypeN × TypeT => q.1.1) x.2⟩
      have hf_emb_inj : Function.Injective f_emb := by
        intro x y h
        have h1 : (f_emb x).1 = (f_emb y).1 := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext h1)
      exact le_trans (Nat.card_le_card_of_injective f_emb hf_emb_inj)
        (goursat_fiber_le N1.1 T.1 (d2 / 18) (hT_gen T.1 T.2))
    calc ∑ p ∈ (Finset.univ : Finset (TypeN × TypeT)),
          (Finset.univ.filter fun R : ValidR => projNT R = p).card
        ≤ ∑ _p ∈ (Finset.univ : Finset (TypeN × TypeT)), (Nat.card D1) ^ (d2 / 18) :=
          Finset.sum_le_sum fun p _ => hfib_le p
      _ = (Finset.univ : Finset (TypeN × TypeT)).card * (Nat.card D1) ^ (d2 / 18) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = Nat.card TypeN * Nat.card TypeT * (Nat.card D1) ^ (d2 / 18) := by
          rw [Finset.card_univ, Fintype.card_prod, ← Nat.card_eq_fintype_card,
            ← Nat.card_eq_fintype_card, mul_assoc]
  have hcardT : Nat.card TypeT ≤ 3 ^ ((d2 / 2) * (d2 / 18)) := by
    calc Nat.card TypeT ≤ (Nat.card D2) ^ (d2 / 18) :=
          card_subgroups_gen_le GoodT (d2 / 18) hT_gen
      _ ≤ (3 ^ (d2 / 2)) ^ (d2 / 18) := Nat.pow_le_pow_left (card_sylow_three_le d2 D2) _
      _ = 3 ^ ((d2 / 2) * (d2 / 18)) := (pow_mul 3 (d2 / 2) (d2 / 18)).symm
  have hcardD1_pow : (Nat.card D1) ^ (d2 / 18) ≤ 3 ^ ((d1 / 2) * (d2 / 18)) := by
    calc (Nat.card D1) ^ (d2 / 18) ≤ (3 ^ (d1 / 2)) ^ (d2 / 18) :=
          Nat.pow_le_pow_left (card_sylow_three_le d1 D1) _
      _ = 3 ^ ((d1 / 2) * (d2 / 18)) := (pow_mul 3 (d1 / 2) (d2 / 18)).symm
  have hDomP_nat : Nat.card DomP ≤
      Nat.card TypeN * 3 ^ ((d2 / 2) * (d2 / 18) + (d1 / 2) * (d2 / 18)) := by
    calc Nat.card DomP ≤ Nat.card ValidR := Nat.card_le_card_of_injective toValidR htoValidR_inj
      _ ≤ Nat.card TypeN * Nat.card TypeT * (Nat.card D1) ^ (d2 / 18) := hValidR_le
      _ ≤ Nat.card TypeN * 3 ^ ((d2 / 2) * (d2 / 18)) * 3 ^ ((d1 / 2) * (d2 / 18)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hcardT) hcardD1_pow
      _ = Nat.card TypeN * 3 ^ ((d2 / 2) * (d2 / 18) + (d1 / 2) * (d2 / 18)) := by
          rw [mul_assoc, ← pow_add]
  have hN_real := hH2 d1 D1
  have hexp_nat : 36 * ((d2 / 2) * (d2 / 18) + (d1 / 2) * (d2 / 18)) ≤ d2 ^ 2 + 2 * d1 * d2 := by
    have h1 : 2 * (d2 / 2) ≤ d2 := Nat.mul_div_le d2 2
    have h2 : 18 * (d2 / 18) ≤ d2 := Nat.mul_div_le d2 18
    have h3 : 2 * (d1 / 2) ≤ d1 := Nat.mul_div_le d1 2
    have p1 := Nat.mul_le_mul h1 h2
    have p2 := Nat.mul_le_mul h3 h2
    nlinarith only [p1, p2]
  have hexp_real : (d1 : ℝ) ^ 2 / 36 + (((d2 / 2) * (d2 / 18) + (d1 / 2) * (d2 / 18) : ℕ) : ℝ) ≤
      (m : ℝ) ^ 2 / 36 := by
    have hr : (36 : ℝ) * (((d2 / 2) * (d2 / 18) + (d1 / 2) * (d2 / 18) : ℕ) : ℝ) ≤
        (d2 : ℝ) ^ 2 + 2 * (d1 : ℝ) * (d2 : ℝ) := by exact_mod_cast hexp_nat
    have hsum_r : (d1 : ℝ) + (d2 : ℝ) = (m : ℝ) := by exact_mod_cast hd_sum
    have hsq : (m : ℝ) ^ 2 = (d1 : ℝ) ^ 2 + (d2 : ℝ) ^ 2 + 2 * (d1 : ℝ) * (d2 : ℝ) := by
      rw [← hsum_r]; ring
    linarith
  have hlog_le : τ * (d1 : ℝ) * Real.logb 2 (max (d1 : ℝ) 2) ≤ τ * (m : ℝ) * Real.logb 2 (m : ℝ) := by
    have hd1_m : d1 ≤ m := by omega
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
    have hmax_le : max (d1 : ℝ) 2 ≤ (m : ℝ) := max_le (by exact_mod_cast hd1_m) hm2
    have hlog_mono : Real.logb 2 (max (d1 : ℝ) 2) ≤ Real.logb 2 (m : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hmax_le
    have hlog_nn : 0 ≤ Real.logb 2 (max (d1 : ℝ) 2) :=
      Real.logb_nonneg (by norm_num) (le_trans (by norm_num) (le_max_right _ _))
    have hd1_r : (d1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hd1_m
    exact mul_le_mul (mul_le_mul_of_nonneg_left hd1_r hτ) hlog_mono hlog_nn (mul_nonneg hτ (Nat.cast_nonneg m))
  calc (Nat.card DomP : ℝ)
      ≤ ((Nat.card TypeN * 3 ^ ((d2 / 2) * (d2 / 18) + (d1 / 2) * (d2 / 18)) : ℕ) : ℝ) := by
        exact_mod_cast hDomP_nat
    _ = (Nat.card TypeN : ℝ) * (3 : ℝ) ^ (((d2 / 2) * (d2 / 18) + (d1 / 2) * (d2 / 18) : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    _ ≤ ((3 : ℝ) ^ ((d1 : ℝ) ^ 2 / 36) * (2 : ℝ) ^ (τ * (d1 : ℝ) * Real.logb 2 (max (d1 : ℝ) 2))) *
          (3 : ℝ) ^ (((d2 / 2) * (d2 / 18) + (d1 / 2) * (d2 / 18) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hN_real (by positivity)
    _ = ((3 : ℝ) ^ ((d1 : ℝ) ^ 2 / 36) *
          (3 : ℝ) ^ (((d2 / 2) * (d2 / 18) + (d1 / 2) * (d2 / 18) : ℕ) : ℝ)) *
          (2 : ℝ) ^ (τ * (d1 : ℝ) * Real.logb 2 (max (d1 : ℝ) 2)) := by ring
    _ = (3 : ℝ) ^ ((d1 : ℝ) ^ 2 / 36 + (((d2 / 2) * (d2 / 18) + (d1 / 2) * (d2 / 18) : ℕ) : ℝ)) *
          (2 : ℝ) ^ (τ * (d1 : ℝ) * Real.logb 2 (max (d1 : ℝ) 2)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    _ ≤ (3 : ℝ) ^ ((m : ℝ) ^ 2 / 36) * (2 : ℝ) ^ (τ * (m : ℝ) * Real.logb 2 (m : ℝ)) :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_real)
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_le)
          (by positivity) (by positivity)

def H1 : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, ∀ T : Subgroup (Equiv.Perm (Fin n)), IsPGroup 3 T →
    (∀ x : Fin n, C ≤ Nat.card (MulAction.orbit T x)) →
    ∃ S : Finset T, S.card ≤ n / 18 ∧ Subgroup.closure (S : Set T) = ⊤

def H2 : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ τ : ℝ, 0 ≤ τ ∧ ∀ n : ℕ, ∀ D : Sylow 3 (Equiv.Perm (Fin n)),
    (Nat.card {H : Subgroup D // ∀ x : Fin n,
      Nat.card (MulAction.orbit (H.map D.toSubgroup.subtype) x) < C} : ℝ) ≤
      (3 : ℝ) ^ ((n : ℝ) ^ 2 / 36) * (2 : ℝ) ^ (τ * (n : ℝ) * Real.logb 2 (max (n : ℝ) 2))

theorem main : H1 → H2 → OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨C, hC1, hC_gen⟩ := h1
  obtain ⟨τ, hτ, hC_sub⟩ := h2 C hC1
  refine ⟨τ + 1, by linarith, fun m hm Q => ?_⟩
  have hfinQ : Finite (Subgroup Q) :=
    Finite.of_injective (fun P : Subgroup Q => (P : Set Q)) SetLike.coe_injective
  let _ := Fintype.ofFinite (Subgroup Q)
  let shortSet (P : Subgroup Q) : Finset (Fin m) :=
    Finset.univ.filter fun x : Fin m =>
      Nat.card (MulAction.orbit (P.map Q.toSubgroup.subtype) x) < C
  have hpart : (Nat.card (Subgroup Q) : ℝ) =
      ∑ S1 : Finset (Fin m),
        (Nat.card {P : Subgroup Q // shortSet P = S1} : ℝ) := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Subgroup Q)))
      (t := (Finset.univ : Finset (Finset (Fin m))))
      (f := shortSet) (fun _ _ => Finset.mem_univ _)
    rw [hfib]
    push_cast
    refine Finset.sum_congr rfl fun S1 _ => ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcard_sets : ((Finset.univ : Finset (Finset (Fin m))).card : ℝ) = (2 : ℝ) ^ (m : ℝ) := by
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    rw [Real.rpow_natCast]
    push_cast; rfl
  have h3_eq : (3 : ℝ) ^ ((m : ℝ) ^ 2 / 36) =
      (2 : ℝ) ^ (Real.logb 2 (3 : ℝ) * (m : ℝ) ^ 2 / 36) := by
    have h23 : (2 : ℝ) ^ Real.logb 2 (3 : ℝ) = (3 : ℝ) :=
      Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
    calc (3 : ℝ) ^ ((m : ℝ) ^ 2 / 36)
        = ((2 : ℝ) ^ Real.logb 2 (3 : ℝ)) ^ ((m : ℝ) ^ 2 / 36) := by rw [h23]
      _ = (2 : ℝ) ^ (Real.logb 2 (3 : ℝ) * ((m : ℝ) ^ 2 / 36)) :=
          (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
      _ = (2 : ℝ) ^ (Real.logb 2 (3 : ℝ) * (m : ℝ) ^ 2 / 36) := by congr 1; ring
  have hm_le_mlog : (m : ℝ) ≤ (m : ℝ) * Real.logb 2 (m : ℝ) := by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
    have hlog1 : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 (m : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hm2
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  calc (Nat.card (Subgroup Q) : ℝ)
      = ∑ S1 : Finset (Fin m), (Nat.card {P : Subgroup Q // shortSet P = S1} : ℝ) := hpart
    _ ≤ ∑ _S1 : Finset (Fin m),
          ((3 : ℝ) ^ ((m : ℝ) ^ 2 / 36) * (2 : ℝ) ^ (τ * (m : ℝ) * Real.logb 2 (m : ℝ))) :=
        Finset.sum_le_sum fun S1 _ => subset_fiber_bound hτ hC_gen hC_sub hm Q S1
    _ = (2 : ℝ) ^ (m : ℝ) *
          ((3 : ℝ) ^ ((m : ℝ) ^ 2 / 36) * (2 : ℝ) ^ (τ * (m : ℝ) * Real.logb 2 (m : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard_sets]
    _ = (2 : ℝ) ^ ((m : ℝ) + Real.logb 2 (3 : ℝ) * (m : ℝ) ^ 2 / 36 +
          τ * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
        rw [h3_eq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
    _ ≤ (2 : ℝ) ^ (Real.logb 2 (3 : ℝ) * (m : ℝ) ^ 2 / 36 +
          (τ + 1) * (m : ℝ) * Real.logb 2 (m : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

end OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1
