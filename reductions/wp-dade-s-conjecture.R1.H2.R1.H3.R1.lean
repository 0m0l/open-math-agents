import OMAReductions.R_wp_dade_s_conjecture_R1_H2_R1

/-!
# Removing subgroups with nontrivial Frattini subgroup from the chain sum

Delete such subgroups in decreasing order of size. At the deletion of Q,
write Z for its Frattini subgroup in the ambient group. In a chain through Q
let B be the last term not containing Z, allowing the implicit trivial term.
Toggle B ⊔ Z immediately after B. This join is strictly below Q, so it has
not yet been deleted. The chain stabilizer is unchanged because it normalizes
both B and Q and hence Z. The cancellation works for arbitrary integer weights
on stabilizers.
-/

namespace OMA.R_wp_dade_s_conjecture_R1_H2_R1_H3_R1

open Subgroup OMA.S_wp_dade_s_conjecture
open scoped Classical

variable {G : Type} [Group G]

private def phi (Q : Subgroup G) : Subgroup G := (frattini Q).map Q.subtype

private theorem normalize_phi {Q : Subgroup G} {g : G} (hg : g ∈ normalizer (Q : Set G)) :
    g ∈ normalizer (phi Q : Set G) := by
  let e : Q ≃* Q := ((MulAut.conj g).subgroupMap Q).trans
    (MulEquiv.subgroupCongr (mem_normalizer_iff_map_conj_eq.mp hg))
  have hfix : ∀ x : Q, e x ∈ frattini Q ↔ x ∈ frattini Q := by
    intro x
    change x ∈ (frattini Q).comap e.toMonoidHom ↔ _
    rw [frattini_characteristic.fixed e]
  apply mem_normalizer_iff.mpr
  intro x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨e y, (hfix y).mpr hy, rfl⟩
  · rintro ⟨y,hy,he⟩
    obtain ⟨w,rfl⟩ := e.surjective y
    exact ⟨w,(hfix w).mp hy,(MulAut.conj g).injective he⟩

private theorem join_lt [Finite G] {B Q : Subgroup G} (hb : B < Q) :
    B ⊔ phi Q < Q := by
  refine lt_of_le_of_ne (sup_le hb.le (map_subtype_le _)) ?_
  intro he
  have htop : (⊤ : Subgroup Q).map Q.subtype = Q := by
    ext x
    exact ⟨fun ⟨y,_,he⟩ => he ▸ y.property, fun hx => ⟨⟨x,hx⟩, mem_top _, rfl⟩⟩
  have ht : B.subgroupOf Q ⊔ frattini Q = ⊤ := by
    apply map_injective Q.subtype_injective
    rw [Subgroup.map_sup, map_subgroupOf_eq_of_le hb.le, htop]
    exact he
  have hb' := map_subgroupOf_eq_of_le hb.le
  rw [frattini_nongenerating ht, htop] at hb'
  exact hb.ne hb'.symm

private theorem norm_join {B Z : Subgroup G} {g : G}
    (hb : g ∈ normalizer (B : Set G)) (hz : g ∈ normalizer (Z : Set G)) :
    g ∈ normalizer ((B ⊔ Z : Subgroup G) : Set G) := by
  rw [mem_normalizer_iff_map_conj_eq, Subgroup.map_sup, mem_normalizer_iff_map_conj_eq.mp hb,
    mem_normalizer_iff_map_conj_eq.mp hz]

private noncomputable def toggle (Z B : Subgroup G) : List (Subgroup G) → List (Subgroup G)
  | [] => []
  | X :: L => if Z ≤ X then
      if X = B ⊔ Z then L else (B ⊔ Z) :: X :: L
    else X :: toggle Z X L

private def Valid (p : ℕ) (s : Finset (Subgroup G)) (Q B : Subgroup G)
    (C : List (Subgroup G)) : Prop :=
  Q ∈ C ∧ C.Pairwise (· < ·) ∧ ∀ X ∈ C, B < X ∧ IsPGroup p X ∧ X ∉ s

private theorem norm_cons {X : Subgroup G} {L : List (Subgroup G)} {g : G} :
    g ∈ chainNormalizer (X :: L) ↔ g ∈ normalizer (X : Set G) ∧ g ∈ chainNormalizer L :=
  Iff.rfl

private theorem toggle_spec [Finite G] {p : ℕ} {s : Finset (Subgroup G)}
    {Q Z : Subgroup G} (hz : Z ≤ Q) (small : ∀ B : Subgroup G, B < Q → B ⊔ Z < Q)
    (free : ∀ X : Subgroup G, X < Q → X ∉ s)
    (C : List (Subgroup G)) (B : Subgroup G) (hn : ¬ Z ≤ B) (hc : Valid p s Q B C) :
    Valid p s Q B (toggle Z B C) ∧ toggle Z B (toggle Z B C) = C ∧
    (-1 : ℤ) ^ (toggle Z B C).length = - (-1 : ℤ) ^ C.length ∧
    ∀ g : G, g ∈ normalizer (Z : Set G) → g ∈ normalizer (B : Set G) →
      (g ∈ chainNormalizer (toggle Z B C) ↔ g ∈ chainNormalizer C) := by
  induction C generalizing B with
  | nil => exact False.elim (List.not_mem_nil hc.1)
  | cons X L ih =>
    obtain ⟨hq, hpw, hall⟩ := hc
    obtain ⟨hlt, htail⟩ := List.pairwise_cons.mp hpw
    have hx := hall X List.mem_cons_self
    have rest (Y) (hy : Y ∈ L) := hall Y (List.mem_cons_of_mem X hy)
    by_cases hzx : Z ≤ X
    · have hj := small B (hall Q hq).1
      by_cases he : X = B ⊔ Z
      · subst X
        have hq' : Q ∈ L := (List.mem_cons.mp hq).resolve_left hj.ne'
        have hback : toggle Z B L = (B ⊔ Z) :: L := by
          cases L with
          | nil => exact False.elim (List.not_mem_nil hq')
          | cons Y T =>
            have hy := hlt Y List.mem_cons_self
            rw [toggle, if_pos (hzx.trans hy.le), if_neg hy.ne']
        rw [toggle, if_pos hzx, if_pos rfl]
        refine ⟨⟨hq', htail, rest⟩, hback, ?_, ?_⟩
        · simp [pow_succ]
        · intro g hg hb
          rw [norm_cons, and_iff_right (norm_join hb hg)]
      · have hjx := lt_of_le_of_ne (sup_le hx.1.le hzx) (Ne.symm he)
        have hbj : B < B ⊔ Z := lt_of_le_of_ne le_sup_left
          (fun e => hn (e.symm ▸ (show Z ≤ B ⊔ Z from le_sup_right)))
        have hjp := hx.2.1.of_injective (inclusion hjx.le) (inclusion_injective hjx.le)
        rw [toggle, if_pos hzx, if_neg he]
        refine ⟨⟨List.mem_cons_of_mem _ hq, List.pairwise_cons.mpr ⟨?_,hpw⟩, ?_⟩, ?_, ?_, ?_⟩
        · intro Y hy
          rcases List.mem_cons.mp hy with rfl | h
          · exact hjx
          · exact hjx.trans (hlt Y h)
        · intro Y hy
          rcases List.mem_cons.mp hy with rfl | h
          · exact ⟨hbj,hjp,free _ hj⟩
          · exact hall Y h
        · rw [toggle, if_pos (show Z ≤ B ⊔ Z from le_sup_right), if_pos rfl]
        · simp [pow_succ]
        · intro g hg hb
          rw [norm_cons, and_iff_right (norm_join hb hg)]
    · have hq' := (List.mem_cons.mp hq).resolve_left (fun e => hzx (e ▸ hz))
      have hv : Valid p s Q X L :=
        ⟨hq',htail,fun Y hy => ⟨hlt Y hy,(rest Y hy).2⟩⟩
      obtain ⟨⟨hm,hw,hr⟩,hi,hs,hg⟩ := ih X hzx hv
      rw [toggle, if_neg hzx]
      refine ⟨⟨List.mem_cons_of_mem _ hm, List.pairwise_cons.mpr
        ⟨fun Y hy => (hr Y hy).1,hw⟩, ?_⟩, ?_, ?_, ?_⟩
      · intro Y hy
        rcases List.mem_cons.mp hy with rfl | h
        · exact hx
        · exact ⟨hx.1.trans (hr Y h).1,(hr Y h).2⟩
      · rw [toggle, if_neg hzx, hi]
      · simp only [List.length_cons, pow_succ, hs, neg_mul]
      · intro g hgz _
        rw [norm_cons,norm_cons]
        exact and_congr_right (fun h => hg g hgz h)

variable [Finite G]

private theorem chain_finite (p : ℕ) : {C : List (Subgroup G) | IsPChain p C}.Finite := by
  let := Fintype.ofFinite (Subgroup G)
  exact (List.finite_length_le _ (Fintype.card (Subgroup G))).subset
    (fun _ h => h.1.nodup.length_le_card)

private noncomputable def chains (p : ℕ) (s : Finset (Subgroup G)) :=
  (chain_finite (G := G) p).toFinset.filter fun C => ∀ X ∈ C, X ∉ s

private theorem mem_chains {p : ℕ} {s : Finset (Subgroup G)} {C : List (Subgroup G)} :
    C ∈ chains p s ↔ IsPChain p C ∧ ∀ X ∈ C, X ∉ s := by
  simp only [chains, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

private theorem through {p : ℕ} {s : Finset (Subgroup G)} {C : List (Subgroup G)}
    {Q : Subgroup G} : C ∈ (chains p s).filter (Q ∈ ·) ↔ Valid p s Q ⊥ C := by
  rw [Finset.mem_filter,mem_chains]
  constructor
  · rintro ⟨⟨⟨hw,ha⟩,hb⟩,hq⟩
    exact ⟨hq,hw,fun X hx => ⟨bot_lt_iff_ne_bot.mpr (ha X hx).1,(ha X hx).2,hb X hx⟩⟩
  · rintro ⟨hq,hw,ha⟩
    exact ⟨⟨⟨hw,fun X hx => ⟨(ha X hx).1.ne',(ha X hx).2.1⟩⟩,
      fun X hx => (ha X hx).2.2⟩,hq⟩

omit [Finite G] in
private theorem norm_term {g : G} {C : List (Subgroup G)} {Q : Subgroup G}
    (hg : g ∈ chainNormalizer C) (hq : Q ∈ C) : g ∈ normalizer (Q : Set G) := by
  induction C with
  | nil => simp at hq
  | cons X L ih =>
    rcases List.mem_cons.mp hq with rfl | h
    · exact (norm_cons.mp hg).1
    · exact ih (norm_cons.mp hg).2 h

private theorem cancel (p : ℕ) (s : Finset (Subgroup G)) (Q : Subgroup G)
    (hb : frattini Q ≠ ⊥) (free : ∀ X : Subgroup G, X < Q → X ∉ s)
    (w : Subgroup G → ℤ) :
    ∑ C ∈ chains p s with Q ∈ C, (-1 : ℤ)^C.length * w (chainNormalizer C) = 0 := by
  have hn : ¬ phi Q ≤ ⊥ := fun h =>
    hb ((map_eq_bot_iff_of_injective _ Q.subtype_injective).mp (le_bot_iff.mp h))
  have spec (C) (hc : C ∈ (chains p s).filter (Q ∈ ·)) :=
    toggle_spec (Z := phi Q) (map_subtype_le (frattini Q)) (fun _ h => join_lt h) free C ⊥ hn (through.mp hc)
  apply Finset.sum_involution (fun C _ => toggle (phi Q) ⊥ C)
  · intro C hc
    obtain ⟨hv,_,hs,he⟩ := spec C hc
    have eq : chainNormalizer (toggle (phi Q) ⊥ C) = chainNormalizer C := by
      ext g
      have aux (hz : g ∈ normalizer (phi Q : Set G)) :=
        he g hz (mem_normalizer_iff_map_conj_eq.mpr (by simp))
      exact ⟨fun h => (aux (normalize_phi (norm_term h hv.1))).mp h,
        fun h => (aux (normalize_phi (norm_term h (through.mp hc).1))).mpr h⟩
    rw [eq,hs,neg_mul,add_neg_cancel]
  · intro C hc _ he
    have hs := (spec C hc).2.2.1
    rw [he] at hs
    exact (pow_ne_zero C.length (by decide : (-1 : ℤ) ≠ 0)) (by omega)
  · intro C hc
    exact through.mpr (spec C hc).1
  · intro C hc
    exact (spec C hc).2.1

private theorem delete_all (p : ℕ) (w : Subgroup G → ℤ)
    (s : Finset (Subgroup G)) (hs : ∀ Q ∈ s, frattini Q ≠ ⊥) :
    ∑ C ∈ chains p s, (-1 : ℤ)^C.length * w (chainNormalizer C) =
    ∑ C ∈ chains p ∅, (-1 : ℤ)^C.length * w (chainNormalizer C) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | h
    · rfl
    obtain ⟨Q,hq,hmin⟩ := Finset.exists_min_image s (fun X => Nat.card X) h
    have free (X : Subgroup G) (hx : X < Q) (hm : X ∈ s.erase Q) : False :=
      (not_lt_of_ge (hmin X (Finset.mem_of_mem_erase hm)))
        (Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.mpr hx))
    have eq : chains p s = (chains p (s.erase Q)).filter (fun C => ¬ Q ∈ C) := by
      ext C
      simp only [Finset.mem_filter,mem_chains,Finset.mem_erase]
      grind
    rw [← ih _ (Finset.erase_ssubset hq) (fun X hm => hs X (Finset.mem_of_mem_erase hm)), eq]
    symm
    exact (Finset.sum_filter_add_sum_filter_not (chains p (s.erase Q)) (Q ∈ ·)
      (fun C => (-1 : ℤ)^C.length * w (chainNormalizer C))).symm.trans
        (by rw [cancel p _ Q (hs Q hq) free w, zero_add])

/-- Nonidentity p-subgroups with trivial Frattini subgroup. -/
private noncomputable def vertices (G : Type) [Group G] [Finite G] (p : ℕ) : Finset (Subgroup G) :=
  (Set.toFinite {Q : Subgroup G | Q ≠ ⊥ ∧ IsPGroup p Q ∧ frattini Q = ⊥}).toFinset

/-- The empty chain is included. -/
private noncomputable def flags (G : Type) [Group G] [Finite G] (p : ℕ) : Finset (List (Subgroup G)) :=
  (chain_finite (G := G) p).toFinset.filter fun C => ∀ Q ∈ C, frattini Q = ⊥

private theorem mem_flags {p : ℕ} {C : List (Subgroup G)} :
    C ∈ flags G p ↔ C.Pairwise (· < ·) ∧ ∀ Q ∈ C, Q ∈ vertices G p := by
  simp only [flags, vertices, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
    IsPChain]
  grind

/-- The reduction works before any character-theoretic weight is chosen. -/
private theorem restrict_flags (p : ℕ) (w : Subgroup G → ℤ) :
    ∑ C ∈ (chain_finite (G := G) p).toFinset, (-1 : ℤ)^C.length * w (chainNormalizer C) =
    ∑ C ∈ flags G p, (-1 : ℤ)^C.length * w (chainNormalizer C) := by
  let s := (Set.toFinite {Q : Subgroup G | frattini Q ≠ ⊥}).toFinset
  have he : chains p s = flags G p := by
    ext C
    simp [chains, s, flags]
  have h0 : chains (G := G) p ∅ = (chain_finite p).toFinset := by simp [chains]
  rw [← h0, ← he]
  exact (delete_all p w s (by simp [s])).symm

/-- Stabilizer weight used in the blockwise sum. -/
private noncomputable def weight (p d : ℕ) (P : Ideal AlgebraicIntegers)
    (χ : IrreducibleCharacter G) (H : Subgroup G) : ℤ :=
  (Nat.card H : ℤ) * localCount p d P χ H

private theorem block_formula (p d : ℕ) (P : Ideal AlgebraicIntegers) (χ : IrreducibleCharacter G) :
    alternatingCount p d P χ =
      ∑ C ∈ flags G p, (-1 : ℤ)^C.length * weight p d P χ (chainNormalizer C) := by
  rw [← restrict_flags]
  unfold alternatingCount
  rw [finsum_eq_sum_of_support_subset _ (s := (chain_finite (G := G) p).toFinset) ?_]
  · refine Finset.sum_congr rfl fun C hc => ?_
    have h : IsPChain p C := by simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hc
    simp only [if_pos h, weight, mul_assoc]
  · intro C hc
    apply (Set.Finite.mem_toFinset _).mpr
    change IsPChain p C
    by_contra hn
    exact hc (by simp [hn])

private theorem antichain_formula (p : ℕ) (w : Subgroup G → ℤ)
    (ha : ∀ A ∈ vertices G p, ∀ B ∈ vertices G p, ¬ A < B) :
    ∑ C ∈ flags G p, (-1 : ℤ)^C.length * w (chainNormalizer C) =
      w ⊤ - ∑ Q ∈ vertices G p, w (normalizer (Q : Set G)) := by
  let e : Subgroup G ↪ List (Subgroup G) := ⟨fun Q => [Q],fun _ _ h => (List.cons.inj h).1⟩
  have ee (x) : e x = [x] := rfl
  have hf : flags G p = insert [] ((vertices G p).map e) := by
    ext C
    rw [mem_flags]
    match C with
    | [] => simp [e]
    | [Q] => simp [Finset.mem_map,ee]
    | A :: B :: L =>
      have hn : ¬ ((A :: B :: L).Pairwise (· < ·) ∧
          ∀ Q ∈ A :: B :: L, Q ∈ vertices G p) :=
        fun h => ha A (h.2 A List.mem_cons_self) B
          (h.2 B (by simp)) ((List.pairwise_cons.mp h.1).1 B List.mem_cons_self)
      exact iff_of_false hn (by simp [Finset.mem_map,ee])
  rw [hf,Finset.sum_insert (by simp [Finset.mem_map,e]),Finset.sum_map]
  have hcn (x : Subgroup G) : chainNormalizer [x] = normalizer (x : Set G) := inf_top_eq _
  have h0 : chainNormalizer ([] : List (Subgroup G)) = ⊤ := rfl
  simp [ee,hcn,h0,sub_eq_add_neg]

/-- When the surviving subgroups are incomparable, only the normalizer
weights at individual subgroups need to be compared with the global weight. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], ¬ Group.IsSolvable G → ∀ p : ℕ,
    p.Prime → 2 ≤ padicValNat p (Nat.card G) → TrivialPCore (G := G) p →
    let V := (Set.toFinite {Q : Subgroup G | Q ≠ ⊥ ∧ IsPGroup p Q ∧ frattini Q = ⊥}).toFinset
    (∀ A ∈ V, ∀ B ∈ V, ¬ A < B) →
    ∀ (P : Ideal AlgebraicIntegers), P.IsMaximal → (p : AlgebraicIntegers) ∈ P →
    ∀ χ : IrreducibleCharacter G,
      (∃ ψ : IrreducibleCharacter G, SameBlock P χ ψ ∧ 0 < defect p ψ) →
      ∀ d : ℕ, d ≤ padicValNat p (Nat.card G) →
        let w := fun H : Subgroup G => (Nat.card H : ℤ) * localCount p d P χ H
        w ⊤ = ∑ Q ∈ V, w (normalizer (Q : Set G))

/-- In higher rank, only flags of subgroups with trivial Frattini subgroup remain. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], ¬ Group.IsSolvable G → ∀ p : ℕ,
    p.Prime → 2 ≤ padicValNat p (Nat.card G) → TrivialPCore (G := G) p →
    let V := (Set.toFinite {Q : Subgroup G | Q ≠ ⊥ ∧ IsPGroup p Q ∧ frattini Q = ⊥}).toFinset
    (∃ A ∈ V, ∃ B ∈ V, A < B) →
    ∀ (P : Ideal AlgebraicIntegers), P.IsMaximal → (p : AlgebraicIntegers) ∈ P →
    ∀ χ : IrreducibleCharacter G,
      (∃ ψ : IrreducibleCharacter G, SameBlock P χ ψ ∧ 0 < defect p ψ) →
      ∀ d : ℕ, d ≤ padicValNat p (Nat.card G) →
        (∑ᶠ C : List (Subgroup G),
          if C.Pairwise (· < ·) ∧ ∀ Q ∈ C, Q ∈ V then
            let H := chainNormalizer C
            (-1 : ℤ)^C.length * ((Nat.card H : ℤ) * localCount p d P χ H)
          else 0) = 0

theorem main : H1 → H2 → OMA.R_wp_dade_s_conjecture_R1_H2_R1.H3 := by
  intro h1 h2 G _ _ hg p hp hv hc P hm hP χ hχ d hd
  rw [block_formula]
  by_cases h : ∃ A ∈ vertices G p, ∃ B ∈ vertices G p, A < B
  · have e := h2 G hg p hp hv hc h P hm hP χ hχ d hd
    change (∑ᶠ C : List (Subgroup G),
      if C.Pairwise (· < ·) ∧ ∀ Q ∈ C, Q ∈ vertices G p then
        (-1 : ℤ)^C.length * weight p d P χ (chainNormalizer C) else 0) = 0 at e
    rw [finsum_eq_sum_of_support_subset _ (s := flags G p) ?_] at e
    · exact (Finset.sum_congr rfl fun _ hC => (if_pos (mem_flags.mp hC)).symm).trans e
    · intro C hC
      apply mem_flags.mpr
      by_contra hn
      exact hC (if_neg hn)
  · have ha : ∀ A ∈ vertices G p, ∀ B ∈ vertices G p, ¬ A < B :=
      fun A a B b hab => h ⟨A,a,B,b,hab⟩
    rw [antichain_formula p _ ha, sub_eq_zero]
    exact h1 G hg p hp hv hc ha P hm hP χ hχ d hd

end OMA.R_wp_dade_s_conjecture_R1_H2_R1_H3_R1
