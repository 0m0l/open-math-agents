import OMAReductions.R_arxiv_2607_27500_R1

-- Credit: @dynamicwebpaige
/- Complete proof of H1 for Quillen Conjecture 2.9:
   For every finite group whose Brown-Quillen complex is contractible and which has
   either p-rank 1 or T.I. (trivial-intersection) Sylow p-subgroups, G has a nontrivial
   normal p-subgroup. Both cases follow from the order-connectedness theorem proved in R1. -/

namespace OMA.Proof_arxiv_2607_27500_R1_H1

private lemma prime_dvd_vertex_card {p : ℕ} (hp : p.Prime)
    {G : Type} [Group G] [Finite G] (E : OMA.S_arxiv_2607_27500.Vertex p G) :
    p ∣ Nat.card E.1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hne : ∃ x ∈ E.1, x ≠ 1 := by
    by_contra h
    push Not at h
    exact E.2.1 ((Subgroup.eq_bot_iff_forall E.1).mpr h)
  obtain ⟨x, hxE, hx1⟩ := hne
  let x' : E.1 := ⟨x, hxE⟩
  have hx'1 : x' ≠ 1 := fun h => hx1 (congrArg Subtype.val h)
  have hdvd_ord : p ∣ orderOf x' := (OMA.R_arxiv_2607_27500_R1.vertex_isPGroup E).dvd_orderOf hx'1
  exact hdvd_ord.trans (orderOf_dvd_natCard x')

private lemma solve_rank_one {p : ℕ} (hp : p.Prime)
    {G : Type} [Group G] [Finite G]
    (hrank : ∀ E : OMA.S_arxiv_2607_27500.Vertex p G, Nat.card E.1 ≤ p)
    (hC : ContractibleSpace (OMA.S_arxiv_2607_27500.realization p G)) :
    ∃ P : Subgroup G, P ≠ ⊥ ∧ P.Normal ∧ IsPGroup p P := by
  have hcard : ∀ E : OMA.S_arxiv_2607_27500.Vertex p G, Nat.card E.1 = p := fun E =>
    le_antisymm (hrank E) (Nat.le_of_dvd Nat.card_pos (prime_dvd_vertex_card hp E))
  have hle_eq : ∀ E F : OMA.S_arxiv_2607_27500.Vertex p G, E.1 ≤ F.1 → E = F := by
    intro E F hEF
    let _ := Fintype.ofFinite E.1
    let _ := Fintype.ofFinite F.1
    have hcardF : Fintype.card E.1 = Fintype.card F.1 := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard E, hcard F]
    let f : E.1 → F.1 := fun x => ⟨x.1, hEF x.2⟩
    have hf_inj : Function.Injective f := fun a b hab =>
      Subtype.ext (congrArg (fun z : F.1 => z.1) hab)
    have hf_surj : Function.Surjective f :=
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcardF⟩).2
    apply Subtype.ext
    apply le_antisymm hEF
    intro y hy
    obtain ⟨⟨x, hx⟩, hxy⟩ := hf_surj ⟨y, hy⟩
    have heq : x = y := congrArg Subtype.val hxy
    rwa [← heq]
  have huniq : ∀ E F : OMA.S_arxiv_2607_27500.Vertex p G, E = F := by
    intro E F
    have hconn := OMA.R_arxiv_2607_27500_R1.poset_connected_of_contractible hC E F
    induction hconn with
    | rel A B h =>
      rcases h with hAB | hBA
      · exact hle_eq A B hAB
      · exact (hle_eq B A hBA).symm
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  obtain ⟨E⟩ := OMA.R_arxiv_2607_27500_R1.nonempty_vertex_of_contractible hC
  have hnorm : E.1.Normal := by
    constructor
    intro n hn g
    let E' : Subgroup G := E.1.map (MulAut.conj g).toMonoidHom
    have hE'_ne : E' ≠ ⊥ := by
      intro hbot
      have hne : ∃ x ∈ E.1, x ≠ 1 := by
        by_contra h
        push Not at h
        exact E.2.1 ((Subgroup.eq_bot_iff_forall E.1).mpr h)
      obtain ⟨x, hxE, hx1⟩ := hne
      have hmem : (MulAut.conj g) x ∈ E' := ⟨x, hxE, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hmem
      exact hx1 ((MulAut.conj g).injective (by simpa using hmem))
    have hE'_comm : ∀ a b : E', a * b = b * a := by
      rintro ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩
      apply Subtype.ext
      change (MulAut.conj g) x * (MulAut.conj g) y = (MulAut.conj g) y * (MulAut.conj g) x
      rw [← map_mul, ← map_mul]
      have hxy : x * y = y * x := congrArg Subtype.val (E.2.2.1 ⟨x, hx⟩ ⟨y, hy⟩)
      rw [hxy]
    have hE'_exp : ∀ a : E', a ^ p = 1 := by
      rintro ⟨_, x, hx, rfl⟩
      apply Subtype.ext
      change ((MulAut.conj g) x) ^ p = 1
      rw [← map_pow]
      have hxp : x ^ p = 1 := congrArg Subtype.val (E.2.2.2 ⟨x, hx⟩)
      rw [hxp, map_one]
    let V' : OMA.S_arxiv_2607_27500.Vertex p G := ⟨E', hE'_ne, hE'_comm, hE'_exp⟩
    have hEq : E' = E.1 := congrArg Subtype.val (huniq V' E)
    have hmem : g * n * g⁻¹ ∈ E' := ⟨n, hn, by simp [MulAut.conj_apply]⟩
    rwa [hEq] at hmem
  exact ⟨E.1, E.2.1, hnorm, OMA.R_arxiv_2607_27500_R1.vertex_isPGroup E⟩

private lemma solve_ti_sylow {p : ℕ} (hp : p.Prime)
    {G : Type} [Group G] [Finite G]
    (hti : ∀ P Q : Sylow p G, P ≠ Q → P.toSubgroup ⊓ Q.toSubgroup = ⊥)
    (hC : ContractibleSpace (OMA.S_arxiv_2607_27500.realization p G)) :
    ∃ P : Subgroup G, P ≠ ⊥ ∧ P.Normal ∧ IsPGroup p P := by
  have : Fact p.Prime := ⟨hp⟩
  let sylowOf : OMA.S_arxiv_2607_27500.Vertex p G → Sylow p G :=
    fun E => (OMA.R_arxiv_2607_27500_R1.vertex_isPGroup E).exists_le_sylow.choose
  have hle : ∀ E : OMA.S_arxiv_2607_27500.Vertex p G, E.1 ≤ (sylowOf E).toSubgroup :=
    fun E => (OMA.R_arxiv_2607_27500_R1.vertex_isPGroup E).exists_le_sylow.choose_spec
  have huniq_syl : ∀ (E : OMA.S_arxiv_2607_27500.Vertex p G) (Q : Sylow p G),
      E.1 ≤ Q.toSubgroup → sylowOf E = Q := by
    intro E Q hEQ
    by_contra hne
    have hinf : (sylowOf E).toSubgroup ⊓ Q.toSubgroup = ⊥ := hti (sylowOf E) Q hne
    have hle_bot : E.1 ≤ ⊥ := (le_inf (hle E) hEQ).trans hinf.le
    exact E.2.1 (le_bot_iff.mp hle_bot)
  have hconst : ∀ E F : OMA.S_arxiv_2607_27500.Vertex p G, sylowOf E = sylowOf F := by
    intro E F
    have hconn := OMA.R_arxiv_2607_27500_R1.poset_connected_of_contractible hC E F
    induction hconn with
    | rel A B h =>
      rcases h with hAB | hBA
      · exact huniq_syl A (sylowOf B) (hAB.trans (hle B))
      · exact (huniq_syl B (sylowOf A) (hBA.trans (hle A))).symm
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  obtain ⟨E₀⟩ := OMA.R_arxiv_2607_27500_R1.nonempty_vertex_of_contractible hC
  let P₀ : Sylow p G := sylowOf E₀
  have hpG : p ∣ Nat.card G :=
    (prime_dvd_vertex_card hp E₀).trans E₀.1.card_subgroup_dvd_card
  have hAll : ∀ Q : Sylow p G, Q = P₀ := by
    intro Q
    have hpQ : p ∣ Nat.card Q := Q.dvd_card_of_dvd_card hpG
    obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card' p hpQ
    have hx_ord_G : orderOf (x : G) = p := by
      simpa [Subgroup.orderOf_coe] using hx_ord
    let H : Subgroup G := Subgroup.zpowers (x : G)
    have hH_le_Q : H ≤ Q.toSubgroup := Subgroup.zpowers_le.mpr x.2
    have hH_ne : H ≠ ⊥ := by
      intro hbot
      have hmem : (x : G) ∈ H := Subgroup.mem_zpowers (x : G)
      rw [hbot, Subgroup.mem_bot] at hmem
      rw [hmem, orderOf_one] at hx_ord_G
      exact hp.ne_one hx_ord_G.symm
    have hH_comm : ∀ a b : H, a * b = b * a := by
      rintro ⟨_, m, rfl⟩ ⟨_, n, rfl⟩
      apply Subtype.ext
      change (x : G) ^ m * (x : G) ^ n = (x : G) ^ n * (x : G) ^ m
      rw [← zpow_add, ← zpow_add, add_comm]
    have hH_exp : ∀ a : H, a ^ p = 1 := by
      rintro ⟨_, m, rfl⟩
      apply Subtype.ext
      change ((x : G) ^ m) ^ p = 1
      have hxp : (x : G) ^ p = 1 := by
        have hpow := pow_orderOf_eq_one (x : G)
        rwa [hx_ord_G] at hpow
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hxp, one_zpow]
    let VQ : OMA.S_arxiv_2607_27500.Vertex p G := ⟨H, hH_ne, hH_comm, hH_exp⟩
    have hQ_eq : sylowOf VQ = Q := huniq_syl VQ Q hH_le_Q
    exact hQ_eq.symm.trans (hconst VQ E₀)
  have : Subsingleton (Sylow p G) := ⟨fun Q₁ Q₂ => (hAll Q₁).trans (hAll Q₂).symm⟩
  have hnorm : P₀.toSubgroup.Normal := Sylow.normal_of_subsingleton P₀
  have hne : P₀.toSubgroup ≠ ⊥ := fun hbot =>
    E₀.2.1 (le_bot_iff.mp ((hle E₀).trans hbot.le))
  exact ⟨P₀.toSubgroup, hne, hnorm, P₀.isPGroup'⟩

end OMA.Proof_arxiv_2607_27500_R1_H1

theorem OMA.solution : OMA.R_arxiv_2607_27500_R1.H1 := by
  intro p hp G _ _ _ hcase hC
  rcases hcase with hrank | hti
  · exact OMA.Proof_arxiv_2607_27500_R1_H1.solve_rank_one hp hrank hC
  · exact OMA.Proof_arxiv_2607_27500_R1_H1.solve_ti_sylow hp hti hC
