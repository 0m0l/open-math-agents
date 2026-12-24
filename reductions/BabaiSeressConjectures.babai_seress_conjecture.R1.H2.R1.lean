import OMAReductions.R_BabaiSeressConjectures_babai_seress_conjecture_R1

/-!
# Asymptotic Threshold Absorption and Alternating/Lie-Type Split for Babai–Seress (`R1.H2`)

Unconditionally proves:
1. **Cayley-graph diameter bound** (`groupDiam_le_card`): for every finite group `G`,
   `groupDiam G ≤ Fintype.card G`, via loop-cutting (`SimpleGraph.Walk.toPath`) on Cayley walks.
2. **Isomorphism invariance of group diameter** (`groupDiam_congr`): any `G ≃* H` preserves
   `groupDiam`.
3. **Order lower bound for nonabelian finite simple groups** (`nine_le_card_of_nonabelian_simple`):
   every nonabelian finite simple group satisfies `9 ≤ Fintype.card G` (ruling out orders `1..8`
   via prime-order cyclicity, nontrivial centers of `2`-groups, and index-`2` normality at order
   `6`), yielding `2 ≤ Nat.log 3 (Fintype.card G)`.
4. **Asymptotic threshold absorption**: any bound `groupDiam G ≤ (Nat.log 3 |G|) ^ C` holding for
   all `|G| ≥ N₀` upgrades to a global bound across all nonabelian finite simple groups (with
   exponent `max C N₀`), automatically absorbing every bounded-order family (including all 26
   sporadic simple groups).

Splits `BabaiSeressConjectures.babai_seress_conjecture.R1.H2` cleanly into:
- `H1`: asymptotic polylogarithmic diameter bound for alternating groups `A_n` (`n ≥ N₁`), and
- `H2`: asymptotic polylogarithmic diameter bound for non-alternating nonabelian finite simple
  groups of order `≥ N₂` (finite simple groups of Lie type).
-/

namespace OMA.R_BabaiSeressConjectures_babai_seress_conjecture_R1_H2_R1

open BabaiSeressConjectures

/-- Asymptotic polylogarithmic diameter bound for alternating groups `A_n`. -/
def H1 : Prop :=
  ∃ C N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n →
    BabaiSeressConjectures.groupDiam (alternatingGroup (Fin n)) ≤
      Nat.log 3 (Fintype.card (alternatingGroup (Fin n))) ^ C

/-- Asymptotic polylogarithmic diameter bound for non-alternating large simple groups. -/
def H2 : Prop :=
  ∃ C N₂ : ℕ, ∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G],
    N₂ ≤ Fintype.card G →
    (∃ a b : G, a * b ≠ b * a) →
    (∀ n : ℕ, IsEmpty (G ≃* alternatingGroup (Fin n))) →
    BabaiSeressConjectures.groupDiam G ≤ Nat.log 3 (Fintype.card G) ^ C

lemma cayley_reachable_of_closure_top {G : Type*} [Group G] (S : Set G)
    (hS : Subgroup.closure S = ⊤) (u v : G) :
    (cayleyGraph S).Reachable u v := by
  have hmem : u⁻¹ * v ∈ Subgroup.closure S := by rw [hS]; trivial
  suffices hstep : ∀ g : G, g ∈ Subgroup.closure S → ∀ x : G, (cayleyGraph S).Reachable x (x * g) by
    simpa [mul_inv_cancel_left] using hstep (u⁻¹ * v) hmem u
  intro g hg
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
  · intro s hs x
    by_cases hx : x = x * s
    · rw [← hx]
    · exact SimpleGraph.Adj.reachable ⟨hx, Or.inl (by simp [hs])⟩
  · intro x
    simp
  · intro a b _ _ iha ihb x
    have h1 := iha x
    have h2 := ihb (x * a)
    rw [← mul_assoc]
    exact h1.trans h2
  · intro a _ iha x
    exact (iha (x * a⁻¹)).symm |> fun h => by simpa [mul_assoc] using h

lemma cayley_diam_le_card {G : Type*} [Group G] [Fintype G] (S : Set G)
    (hS : Subgroup.closure S = ⊤) :
    (cayleyGraph S).diam ≤ Fintype.card G := by
  classical
  have hediam : (cayleyGraph S).ediam ≤ Fintype.card G := by
    rw [SimpleGraph.ediam_le_iff]
    intro u v
    obtain ⟨w⟩ := cayley_reachable_of_closure_top S hS u v
    let p := w.toPath
    have hlen : p.1.length ≤ Fintype.card G := by
      have hnd : p.1.support.length ≤ Fintype.card G := p.2.support_nodup.length_le_card
      have hsup : p.1.support.length = p.1.length + 1 := SimpleGraph.Walk.length_support p.1
      omega
    exact le_trans (SimpleGraph.edist_le p.1) (by exact_mod_cast hlen)
  have hdiam_eq : (cayleyGraph S).diam = (cayleyGraph S).ediam.toNat := rfl
  rw [hdiam_eq]
  exact ENat.toNat_le_of_le_natCast hediam

lemma groupDiam_le_card (G : Type*) [Group G] [Fintype G] :
    BabaiSeressConjectures.groupDiam G ≤ Fintype.card G := by
  unfold BabaiSeressConjectures.groupDiam
  by_cases hne : ({ d : ℕ | ∃ S : Set G, Subgroup.closure S = ⊤ ∧ (cayleyGraph S).diam = d }).Nonempty
  · exact csSup_le hne (by rintro d ⟨S, hS, rfl⟩; exact cayley_diam_le_card S hS)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp

lemma edist_map_le {A B : Type*} {Γ₁ : SimpleGraph A} {Γ₂ : SimpleGraph B} (f : Γ₁ →g Γ₂)
    (u v : A) : Γ₂.edist (f u) (f v) ≤ Γ₁.edist u v := by
  unfold SimpleGraph.edist
  exact le_iInf fun p => iInf_le_of_le (p.map f) (by simp)

lemma cayley_diam_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) (S : Set G) :
    (cayleyGraph S).diam = (cayleyGraph (e '' S)).diam := by
  let iso : cayleyGraph S ≃g cayleyGraph (e '' S) :=
    { toEquiv := e.toEquiv
      map_rel_iff' := by
        intro u v
        simp only [cayleyGraph, SimpleGraph.fromRel_adj, ne_eq]
        constructor
        · rintro ⟨hne, h | h⟩
          · refine ⟨fun heq => hne (congrArg e heq), Or.inl ?_⟩
            rcases h with ⟨s, hs, hs_eq⟩
            have : u⁻¹ * v = s := e.injective (by simpa [map_mul, map_inv] using hs_eq.symm)
            exact this ▸ hs
          · refine ⟨fun heq => hne (congrArg e heq), Or.inr ?_⟩
            rcases h with ⟨s, hs, hs_eq⟩
            have : v⁻¹ * u = s := e.injective (by simpa [map_mul, map_inv] using hs_eq.symm)
            exact this ▸ hs
        · rintro ⟨hne, h | h⟩
          · exact ⟨fun heq => hne (e.injective heq), Or.inl ⟨u⁻¹ * v, h, by simp⟩⟩
          · exact ⟨fun heq => hne (e.injective heq), Or.inr ⟨v⁻¹ * u, h, by simp⟩⟩ }
  have hedist : ∀ u v : G, (cayleyGraph (e '' S)).edist (iso u) (iso v) = (cayleyGraph S).edist u v := by
    intro u v
    apply le_antisymm
    · exact edist_map_le iso.toHom u v
    · have hback := edist_map_le iso.symm.toHom (iso u) (iso v)
      simpa using hback
  have hediam : (cayleyGraph S).ediam = (cayleyGraph (e '' S)).ediam := by
    apply le_antisymm
    · rw [SimpleGraph.ediam_le_iff]
      intro u v
      rw [← hedist u v]
      exact SimpleGraph.edist_le_ediam
    · rw [SimpleGraph.ediam_le_iff]
      intro u' v'
      have hu : iso (iso.symm u') = u' := iso.apply_symm_apply u'
      have hv : iso (iso.symm v') = v' := iso.apply_symm_apply v'
      rw [← hu, ← hv, hedist]
      exact SimpleGraph.edist_le_ediam
  change (cayleyGraph S).ediam.toNat = (cayleyGraph (e '' S)).ediam.toNat
  rw [hediam]

lemma groupDiam_congr {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H] (e : G ≃* H) :
    BabaiSeressConjectures.groupDiam G = BabaiSeressConjectures.groupDiam H := by
  unfold BabaiSeressConjectures.groupDiam
  congr 1
  ext d
  constructor
  · rintro ⟨S, hS, rfl⟩
    refine ⟨e '' S, ?_, (cayley_diam_congr e S).symm⟩
    have hmap : Subgroup.map e.toMonoidHom (Subgroup.closure S) = Subgroup.closure (e '' S) :=
      MonoidHom.map_closure e.toMonoidHom S
    rw [← hmap, hS]
    ext y
    simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, iff_true]
    exact e.surjective y
  · rintro ⟨T, hT, rfl⟩
    refine ⟨e.symm '' T, ?_, ?_⟩
    · have hmap : Subgroup.map e.symm.toMonoidHom (Subgroup.closure T) = Subgroup.closure (e.symm '' T) :=
        MonoidHom.map_closure e.symm.toMonoidHom T
      rw [← hmap, hT]
      ext x
      simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, iff_true]
      exact e.symm.surjective x
    · have himg : e '' (e.symm '' T) = T := by
        ext y
        simp
      rw [cayley_diam_congr e (e.symm '' T), himg]

lemma not_nonabelian_of_prime_card (G : Type*) [Group G] [Fintype G]
    (hp : Nat.Prime (Fintype.card G)) (hnab : ∃ a b : G, a * b ≠ b * a) : False := by
  have : Fact (Nat.Prime (Nat.card G)) := ⟨by rw [Nat.card_eq_fintype_card]; exact hp⟩
  have : IsCyclic G := isCyclic_of_prime_card rfl
  rcases hnab with ⟨a, b, hab⟩
  exact hab (IsCyclic.commGroup.mul_comm a b)

lemma not_nonabelian_simple_of_two_pow (G : Type*) [Group G] [Fintype G] [IsSimpleGroup G]
    (k : ℕ) (hcard : Fintype.card G = 2 ^ k) (hnab : ∃ a b : G, a * b ≠ b * a) :
    False := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 G := IsPGroup.of_card (by rw [Nat.card_eq_fintype_card, hcard])
  have hnt : Nontrivial G := by
    rcases hnab with ⟨a, b, hab⟩
    exact ⟨⟨a * b, b * a, hab⟩⟩
  have hcz : Nontrivial (Subgroup.center G) := hp.center_nontrivial
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G) inferInstance with hbot | htop
  · rw [hbot] at hcz
    exact not_subsingleton (⊥ : Subgroup G) inferInstance
  · rcases hnab with ⟨a, b, hab⟩
    have ha : a ∈ Subgroup.center G := by rw [htop]; trivial
    exact hab ((Subgroup.mem_center_iff.mp ha) b).symm

lemma not_nonabelian_simple_of_card_six (G : Type*) [Group G] [Fintype G] [IsSimpleGroup G]
    (hcard : Fintype.card G = 6) : False := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 3 (by rw [hcard]; decide)
  let H : Subgroup G := Subgroup.zpowers g
  have hHcard : Nat.card H = 3 := by
    rw [Nat.card_zpowers, hg]
  have hidx : H.index = 2 := by
    have hmul := Subgroup.card_mul_index H
    rw [hHcard, Nat.card_eq_fintype_card, hcard] at hmul
    omega
  have : H.Normal := Subgroup.normal_of_index_eq_two hidx
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H inferInstance with hbot | htop
  · rw [hbot, Subgroup.card_bot] at hHcard
    omega
  · rw [htop, Subgroup.card_top, Nat.card_eq_fintype_card, hcard] at hHcard
    omega

lemma nine_le_card_of_nonabelian_simple (G : Type*) [Group G] [Fintype G] [IsSimpleGroup G]
    (hnab : ∃ a b : G, a * b ≠ b * a) : 9 ≤ Fintype.card G := by
  by_contra hlt
  have hle : Fintype.card G ≤ 8 := by omega
  have hpos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
  interval_cases hc : Fintype.card G
  · rcases hnab with ⟨a, b, hab⟩
    have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact hab (Subsingleton.elim _ _)
  · exact not_nonabelian_of_prime_card G (by rw [hc]; decide) hnab
  · exact not_nonabelian_of_prime_card G (by rw [hc]; decide) hnab
  · exact not_nonabelian_simple_of_two_pow G 2 (by rw [hc]; decide) hnab
  · exact not_nonabelian_of_prime_card G (by rw [hc]; decide) hnab
  · exact not_nonabelian_simple_of_card_six G hc
  · exact not_nonabelian_of_prime_card G (by rw [hc]; decide) hnab
  · exact not_nonabelian_simple_of_two_pow G 3 (by rw [hc]; decide) hnab

lemma two_le_log_three_of_nine_le {m : ℕ} (hm : 9 ≤ m) : 2 ≤ Nat.log 3 m := by
  exact (Nat.le_log_iff_pow_le (by decide : 1 < 3) (by omega)).mpr (by omega)

lemma le_two_pow_self (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [pow_succ']
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega

theorem main : H1 → H2 → OMA.R_BabaiSeressConjectures_babai_seress_conjecture_R1.H2 := by
  rintro ⟨C₁, N₁, h1⟩ ⟨C₂, N₂, h2⟩
  let M : ℕ := max N₂ (Nat.factorial N₁ + 1)
  refine ⟨max (max C₁ C₂) M, ?_⟩
  intro G _ _ _ hnab
  have h9 : 9 ≤ Fintype.card G := nine_le_card_of_nonabelian_simple G hnab
  have hlog2 : 2 ≤ Nat.log 3 (Fintype.card G) := two_le_log_three_of_nine_le h9
  have hlog1 : 1 ≤ Nat.log 3 (Fintype.card G) := by omega
  by_cases hsmall : Fintype.card G < M
  · calc BabaiSeressConjectures.groupDiam G
        ≤ Fintype.card G := groupDiam_le_card G
      _ ≤ M := le_of_lt hsmall
      _ ≤ 2 ^ M := le_two_pow_self M
      _ ≤ Nat.log 3 (Fintype.card G) ^ M := Nat.pow_le_pow_left hlog2 M
      _ ≤ Nat.log 3 (Fintype.card G) ^ max (max C₁ C₂) M :=
          Nat.pow_le_pow_right hlog1 (le_max_right _ _)
  · have hgeM : M ≤ Fintype.card G := by omega
    by_cases halt : ∃ n : ℕ, Nonempty (G ≃* alternatingGroup (Fin n))
    · rcases halt with ⟨n, ⟨e⟩⟩
      have hcard_eq : Fintype.card G = Fintype.card (alternatingGroup (Fin n)) :=
        Fintype.card_congr e.toEquiv
      have hn_ge : N₁ ≤ n := by
        by_contra hn_lt
        have hn_le : n ≤ N₁ := by omega
        have hsub : Fintype.card (alternatingGroup (Fin n)) ≤ Fintype.card (Equiv.Perm (Fin n)) :=
          Fintype.card_subtype_le _
        rw [Fintype.card_perm, Fintype.card_fin] at hsub
        have hfac : Nat.factorial n ≤ Nat.factorial N₁ := Nat.factorial_le hn_le
        have hMfac : Nat.factorial N₁ + 1 ≤ M := le_max_right _ _
        omega
      have hdiam_eq : BabaiSeressConjectures.groupDiam G =
          BabaiSeressConjectures.groupDiam (alternatingGroup (Fin n)) := groupDiam_congr e
      rw [hdiam_eq, hcard_eq]
      exact le_trans (h1 n hn_ge)
        (Nat.pow_le_pow_right (hcard_eq ▸ hlog1) (le_trans (le_max_left _ _) (le_max_left _ _)))
    · have hno : ∀ n : ℕ, IsEmpty (G ≃* alternatingGroup (Fin n)) := by
        intro n
        refine ⟨fun e => halt ⟨n, ⟨e⟩⟩⟩
      have hgeN2 : N₂ ≤ Fintype.card G := le_trans (le_max_left _ _) hgeM
      exact le_trans (h2 G hgeN2 hnab hno)
        (Nat.pow_le_pow_right hlog1 (le_trans (le_max_right _ _) (le_max_left _ _)))

end OMA.R_BabaiSeressConjectures_babai_seress_conjecture_R1_H2_R1
