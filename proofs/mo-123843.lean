import OMAStatements.S_mo_123843

namespace MO123843

open OMA.S_mo_123843

/-! ### Section 1: Commuting elements in a FreeGroup -/

private def invLetter {α : Type*} (a : α × Bool) : α × Bool := (a.1, !a.2)

private lemma invLetter_invLetter {α : Type*} (a : α × Bool) : invLetter (invLetter a) = a := by
  cases a with | mk x b => cases b <;> rfl

private lemma invRev_singleton {α : Type*} (a : α × Bool) :
    FreeGroup.invRev [a] = [invLetter a] := rfl

private lemma invRev_append {α : Type*} (u v : List (α × Bool)) :
    FreeGroup.invRev (u ++ v) = FreeGroup.invRev v ++ FreeGroup.invRev u := by
  simp [FreeGroup.invRev]

private lemma invRev_length {α : Type*} (u : List (α × Bool)) :
    (FreeGroup.invRev u).length = u.length := by
  simp [FreeGroup.invRev]

private lemma isReduced_of_append_left {α : Type*} {u v : List (α × Bool)}
    (h : FreeGroup.IsReduced (u ++ v)) : FreeGroup.IsReduced u :=
  List.IsChain.left_of_append h

private lemma isReduced_of_append_right {α : Type*} {u v : List (α × Bool)}
    (h : FreeGroup.IsReduced (u ++ v)) : FreeGroup.IsReduced v :=
  List.IsChain.right_of_append h

private lemma reduce_eq_self_of_isReduced {α : Type*} [DecidableEq α] {l : List (α × Bool)}
    (h : FreeGroup.IsReduced l) : FreeGroup.reduce l = l :=
  FreeGroup.isReduced_iff_reduce_eq.mp h

private lemma mk_pair_invLetter {α : Type*} [DecidableEq α] (a : α × Bool) :
    FreeGroup.mk [a, invLetter a] = (1 : FreeGroup α) := by
  apply FreeGroup.reduce.exact
  rw [FreeGroup.reduce.cons, FreeGroup.reduce.cons]
  cases a with | mk x sa => cases sa <;> simp [invLetter, FreeGroup.reduce]

private lemma list_exists_append_singleton {α : Type*} {l : List α} (hl : l ≠ []) :
    ∃ l' : List α, ∃ a : α, l = l' ++ [a] := by
  induction l using List.reverseRecOn with
  | nil => exact absurd rfl hl
  | append_singleton l' a _ => exact ⟨l', a, rfl⟩

private lemma reduce_append_decomp {α : Type*} [DecidableEq α] :
    ∀ (u v : List (α × Bool)), FreeGroup.IsReduced u → FreeGroup.IsReduced v →
      ∃ u' v' c : List (α × Bool),
        u = u' ++ c ∧ v = FreeGroup.invRev c ++ v' ∧
        FreeGroup.IsReduced (u' ++ v') ∧ FreeGroup.reduce (u ++ v) = u' ++ v' := by
  intro u
  induction u using List.reverseRecOn with
  | nil =>
    intro v _ hv
    exact ⟨[], v, [], rfl, rfl, hv, by simpa using reduce_eq_self_of_isReduced hv⟩
  | append_singleton u' a ih =>
    intro v hu hv
    cases v with
    | nil =>
      refine ⟨u' ++ [a], [], [], by rw [List.append_nil], by rfl,
        by rw [List.append_nil]; exact hu, ?_⟩
      rw [List.append_nil]
      exact reduce_eq_self_of_isReduced hu
    | cons b v' =>
      by_cases hcancel : a.1 = b.1 ∧ a.2 = !b.2
      · have hba : b = invLetter a := by
          cases a with | mk x sa =>
          cases b with | mk y sb =>
          rcases hcancel with ⟨h1, h2⟩
          simp only [invLetter]
          cases sa <;> cases sb <;> simp at h2 ⊢ <;> exact h1.symm
        have hu' : FreeGroup.IsReduced u' := isReduced_of_append_left hu
        have hv' : FreeGroup.IsReduced v' := isReduced_of_append_right (u := [b]) hv
        obtain ⟨u₁, v₁, c, hu₁, hv₁, hred, hEq⟩ := ih v' hu' hv'
        refine ⟨u₁, v₁, c ++ [a], ?_, ?_, hred, ?_⟩
        · rw [hu₁, List.append_assoc]
        · rw [invRev_append, invRev_singleton, ← hba, List.singleton_append, List.cons_append,
            hv₁]
        · have hmk : FreeGroup.mk ((u' ++ [a]) ++ (b :: v')) = FreeGroup.mk (u' ++ v') := by
            have h1 : FreeGroup.mk ([a] ++ [b]) = (1 : FreeGroup α) := by
              rw [hba]; exact mk_pair_invLetter a
            have h2 : (u' ++ [a]) ++ (b :: v') = u' ++ ([a] ++ [b]) ++ v' := by
              simp only [List.append_assoc, List.cons_append, List.nil_append]
            rw [h2, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, h1, mul_one, FreeGroup.mul_mk]
          have htw := congrArg FreeGroup.toWord hmk
          simp only [FreeGroup.toWord_mk] at htw
          rw [htw, hEq]
      · have hred : FreeGroup.IsReduced ((u' ++ [a]) ++ (b :: v')) := by
          change List.IsChain _ _
          rw [List.isChain_append]
          refine ⟨hu, hv, ?_⟩
          intro x hx y hy
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a []),
            List.getLast?_singleton] at hx
          simp only [Option.mem_def, Option.some.injEq] at hx
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          subst hx; subst hy
          intro h1
          cases a with | mk ax sa =>
          cases b with | mk bx sb =>
          simp only at h1 hcancel
          cases sa <;> cases sb <;> simp_all
        exact ⟨u' ++ [a], b :: v', [], by simp, by simp [FreeGroup.invRev], hred,
          reduce_eq_self_of_isReduced hred⟩

private lemma toWord_mk_length_le {α : Type*} [DecidableEq α] (l : List (α × Bool)) :
    (FreeGroup.mk l).toWord.length ≤ l.length := by
  rw [FreeGroup.toWord_mk]
  induction l with
  | nil => simp [FreeGroup.reduce]
  | cons a tl ih =>
    rw [FreeGroup.reduce.cons]
    cases h : FreeGroup.reduce tl with
    | nil => simp
    | cons hd rest =>
      rw [h] at ih
      dsimp only
      split_ifs <;> simp only [List.length_cons] at ih ⊢ <;> omega

private lemma freeGroup_comm_dependent {α : Type*} [DecidableEq α] :
    ∀ n : ℕ, ∀ x y : FreeGroup α,
      x.toWord.length + y.toWord.length ≤ n →
      x * y = y * x →
      ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ x ^ a * y ^ b = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y hlen hcomm
    by_cases hx : x = 1
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hx]⟩
    by_cases hy : y = 1
    · exact ⟨0, 1, Or.inr one_ne_zero, by simp [hy]⟩
    suffices hle : ∀ x y : FreeGroup α,
        x.toWord.length + y.toWord.length ≤ n →
        x ≠ 1 → y ≠ 1 → x.toWord.length ≤ y.toWord.length →
        x * y = y * x →
        ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ x ^ a * y ^ b = 1 by
      rcases le_total x.toWord.length y.toWord.length with h | h
      · exact hle x y hlen hx hy h hcomm
      · obtain ⟨a, b, hne, heq⟩ := hle y x (by omega) hy hx h hcomm.symm
        refine ⟨b, a, hne.symm, ?_⟩
        have hc : Commute (x ^ b) (y ^ a) :=
          Commute.zpow_left (Commute.zpow_right (show Commute x y from hcomm) a) b
        rw [hc.eq, heq]
    clear hx hy hlen hcomm x y
    intro x y hlen hx hy hxy hcomm
    have hux : x.toWord ≠ [] := fun h => hx (by rw [← FreeGroup.mk_toWord (x := x), h]; rfl)
    obtain ⟨u₁, v₁, c₁, hu₁, hv₁, _, hred₁⟩ :=
      reduce_append_decomp x.toWord y.toWord FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord
    obtain ⟨v₂, u₂, c₂, hv₂, hu₂, _, hred₂⟩ :=
      reduce_append_decomp y.toWord x.toWord FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord
    have heq_word : u₁ ++ v₁ = v₂ ++ u₂ := by
      have h := congrArg FreeGroup.toWord hcomm
      rw [FreeGroup.toWord_mul, FreeGroup.toWord_mul, hred₁, hred₂] at h
      exact h
    have hlen_u₁ : x.toWord.length = u₁.length + c₁.length := by rw [hu₁, List.length_append]
    have hlen_v₁ : y.toWord.length = c₁.length + v₁.length := by
      rw [hv₁, List.length_append, invRev_length]
    have hlen_v₂ : y.toWord.length = v₂.length + c₂.length := by rw [hv₂, List.length_append]
    have hlen_u₂ : x.toWord.length = c₂.length + u₂.length := by
      rw [hu₂, List.length_append, invRev_length]
    have hlen_eq : u₁.length + v₁.length = v₂.length + u₂.length := by
      have := congrArg List.length heq_word; simpa using this
    have hc_len : c₁.length = c₂.length := by omega
    by_cases hc₁ : c₁ = []
    · have hc₂ : c₂ = [] := List.eq_nil_of_length_eq_zero (by simp [hc₁] at hc_len; omega)
      simp only [hc₁, hc₂, List.append_nil, List.nil_append, FreeGroup.invRev,
        List.reverse_nil, List.map_nil] at hu₁ hv₁ hv₂ hu₂
      rw [← hu₁, ← hv₁, ← hv₂, ← hu₂] at heq_word
      have hpref : ∃ w, y.toWord = x.toWord ++ w := by
        refine ⟨y.toWord.drop x.toWord.length, ?_⟩
        have ht : y.toWord.take x.toWord.length = x.toWord := by
          have h1 := congrArg (List.take x.toWord.length) heq_word
          rw [List.take_left, List.take_append_of_le_length hxy] at h1
          exact h1.symm
        conv_lhs => rw [← List.take_append_drop x.toWord.length y.toWord, ht]
      obtain ⟨w, hw⟩ := hpref
      have hinv_mul : x⁻¹ * y = FreeGroup.mk w := by
        rw [← FreeGroup.mk_toWord (x := x), ← FreeGroup.mk_toWord (x := y), hw,
          ← FreeGroup.mul_mk, inv_mul_cancel_left]
      have hlen_lt : x.toWord.length + (x⁻¹ * y).toWord.length < n := by
        have h1 : (x⁻¹ * y).toWord.length ≤ w.length := by
          rw [hinv_mul]; exact toWord_mk_length_le w
        have h2 : y.toWord.length = x.toWord.length + w.length := by rw [hw, List.length_append]
        have h3 : 0 < x.toWord.length := List.length_pos_of_ne_nil hux
        omega
      have hcomm' : x * (x⁻¹ * y) = (x⁻¹ * y) * x := by
        rw [mul_inv_cancel_left]
        calc y = x⁻¹ * (x * y) := by rw [inv_mul_cancel_left]
          _ = x⁻¹ * (y * x) := by rw [hcomm]
          _ = x⁻¹ * y * x := by rw [mul_assoc]
      obtain ⟨a, b, hne, hrel⟩ :=
        ih (x.toWord.length + (x⁻¹ * y).toWord.length) hlen_lt x (x⁻¹ * y) le_rfl hcomm'
      refine ⟨a - b, b, ?_, ?_⟩
      · rcases hne with ha | hb
        · by_cases hb0 : b = 0
          · left; omega
          · right; exact hb0
        · right; exact hb
      · have hcxy : Commute x⁻¹ y := Commute.inv_left (show Commute x y from hcomm)
        have hpow : (x⁻¹ * y) ^ b = x ^ (-b) * y ^ b := by
          rw [hcxy.mul_zpow, inv_zpow, zpow_neg]
        rw [hpow, ← mul_assoc, ← zpow_add] at hrel
        simpa [sub_eq_add_neg] using hrel
    · by_cases hu₁_nil : u₁ = []
      · have hxy_eq : x * y = FreeGroup.mk v₁ := by
          rw [← FreeGroup.mk_toWord (x := x * y), FreeGroup.toWord_mul, hred₁, hu₁_nil,
            List.nil_append]
        have hlen_lt : x.toWord.length + (x * y).toWord.length < n := by
          have h1 : (x * y).toWord.length ≤ v₁.length := by
            rw [hxy_eq]; exact toWord_mk_length_le v₁
          have h3 : 0 < x.toWord.length := List.length_pos_of_ne_nil hux
          have h4 : u₁.length = 0 := by simp [hu₁_nil]
          omega
        have hcomm' : x * (x * y) = (x * y) * x := by
          calc x * (x * y) = x * (y * x) := by rw [hcomm]
            _ = (x * y) * x := by rw [mul_assoc]
        obtain ⟨a, b, hne, hrel⟩ :=
          ih (x.toWord.length + (x * y).toWord.length) hlen_lt x (x * y) le_rfl hcomm'
        refine ⟨a + b, b, ?_, ?_⟩
        · rcases hne with ha | hb
          · by_cases hb0 : b = 0
            · left; omega
            · right; exact hb0
          · right; exact hb
        · have hpow : (x * y) ^ b = x ^ b * y ^ b :=
            (show Commute x y from hcomm).mul_zpow b
          rw [hpow, ← mul_assoc, ← zpow_add] at hrel
          exact hrel
      · have hc₁_pos : 0 < c₁.length := List.length_pos_of_ne_nil hc₁
        have hc₂ : c₂ ≠ [] := fun h => by
          have : c₂.length = 0 := by simp [h]
          omega
        have hv₂_ne : v₂ ≠ [] := by
          intro h
          have : v₂.length = 0 := by simp [h]
          have : 0 < u₁.length := List.length_pos_of_ne_nil hu₁_nil
          omega
        cases hu₁_cons : u₁ with
        | nil => exact absurd hu₁_cons hu₁_nil
        | cons a u₁' =>
          cases hv₂_cons : v₂ with
          | nil => exact absurd hv₂_cons hv₂_ne
          | cons b v₂' =>
            rw [hu₁_cons, hv₂_cons, List.cons_append, List.cons_append] at heq_word
            have hab : a = b := (List.cons.inj heq_word).1
            subst hab
            obtain ⟨c₁', d₁, hc₁_eq⟩ := list_exists_append_singleton hc₁
            obtain ⟨c₂', d₂, hc₂_eq⟩ := list_exists_append_singleton hc₂
            have hd₁ : invLetter d₁ = a := by
              have h1 := hv₁
              rw [hc₁_eq, invRev_append, invRev_singleton,
                List.singleton_append, List.cons_append] at h1
              rw [hv₂, hv₂_cons, List.cons_append] at h1
              exact (List.cons.inj h1).1.symm
            have hd₂ : invLetter d₂ = a := by
              have h1 := hu₂
              rw [hc₂_eq, invRev_append, invRev_singleton,
                List.singleton_append, List.cons_append] at h1
              rw [hu₁, hu₁_cons, List.cons_append] at h1
              exact (List.cons.inj h1).1.symm
            have hd₁' : d₁ = invLetter a := by rw [← hd₁, invLetter_invLetter]
            have hd₂' : d₂ = invLetter a := by rw [← hd₂, invLetter_invLetter]
            set g : FreeGroup α := FreeGroup.mk [a]
            have hginv : g⁻¹ = FreeGroup.mk [invLetter a] := by
              change (FreeGroup.mk [a])⁻¹ = FreeGroup.mk [invLetter a]
              rw [FreeGroup.inv_mk]; rfl
            have hgx : g⁻¹ * x * g = FreeGroup.mk (u₁' ++ c₁') := by
              have hxw : x.toWord = [a] ++ (u₁' ++ c₁') ++ [invLetter a] := by
                rw [hu₁, hu₁_cons, hc₁_eq, hd₁']
                simp [List.append_assoc]
              have hxmk : x = g * FreeGroup.mk (u₁' ++ c₁') * g⁻¹ := by
                rw [← FreeGroup.mk_toWord (x := x), hxw, hginv]
                simp [g, FreeGroup.mul_mk]
              rw [hxmk]; group
            have hgy : g⁻¹ * y * g = FreeGroup.mk (v₂' ++ c₂') := by
              have hyw : y.toWord = [a] ++ (v₂' ++ c₂') ++ [invLetter a] := by
                rw [hv₂, hv₂_cons, hc₂_eq, hd₂']
                simp [List.append_assoc]
              have hymk : y = g * FreeGroup.mk (v₂' ++ c₂') * g⁻¹ := by
                rw [← FreeGroup.mk_toWord (x := y), hyw, hginv]
                simp [g, FreeGroup.mul_mk]
              rw [hymk]; group
            have hlen_lt : (g⁻¹ * x * g).toWord.length + (g⁻¹ * y * g).toWord.length < n := by
              have h1 : (g⁻¹ * x * g).toWord.length ≤ (u₁' ++ c₁').length := by
                rw [hgx]; exact toWord_mk_length_le _
              have h2 : (g⁻¹ * y * g).toWord.length ≤ (v₂' ++ c₂').length := by
                rw [hgy]; exact toWord_mk_length_le _
              have h3 : u₁.length = u₁'.length + 1 := by rw [hu₁_cons]; simp
              have h4 : c₁.length = c₁'.length + 1 := by rw [hc₁_eq]; simp
              have h5 : v₂.length = v₂'.length + 1 := by rw [hv₂_cons]; simp
              have h6 : c₂.length = c₂'.length + 1 := by rw [hc₂_eq]; simp
              simp only [List.length_append] at h1 h2
              omega
            have hcomm' : (g⁻¹ * x * g) * (g⁻¹ * y * g) = (g⁻¹ * y * g) * (g⁻¹ * x * g) := by
              calc (g⁻¹ * x * g) * (g⁻¹ * y * g) = g⁻¹ * (x * y) * g := by group
                _ = g⁻¹ * (y * x) * g := by rw [hcomm]
                _ = (g⁻¹ * y * g) * (g⁻¹ * x * g) := by group
            obtain ⟨p, q, hne, hrel⟩ :=
              ih ((g⁻¹ * x * g).toWord.length + (g⁻¹ * y * g).toWord.length) hlen_lt
                (g⁻¹ * x * g) (g⁻¹ * y * g) le_rfl hcomm'
            refine ⟨p, q, hne, ?_⟩
            have hconj : g⁻¹ * (x ^ p * y ^ q) * g = (g⁻¹ * x * g) ^ p * (g⁻¹ * y * g) ^ q := by
              have h1 : (g⁻¹ * x * g) ^ p = g⁻¹ * x ^ p * g := by
                simpa [MulAut.conj_apply] using (map_zpow (MulAut.conj g⁻¹) x p).symm
              have h2 : (g⁻¹ * y * g) ^ q = g⁻¹ * y ^ q * g := by
                simpa [MulAut.conj_apply] using (map_zpow (MulAut.conj g⁻¹) y q).symm
              rw [h1, h2]; group
            rw [← hconj] at hrel
            have : g * (g⁻¹ * (x ^ p * y ^ q) * g) * g⁻¹ = g * 1 * g⁻¹ := by rw [hrel]
            simpa [mul_assoc] using this

/-! ### Section 2: `NoZ2OrAbelian` and group-theoretic helpers -/

def NoZ2OrAbelian {G : Type*} [Group G] (S : Subgroup G) : Prop :=
  (∀ x y : G, x ∈ S → y ∈ S → x * y = y * x →
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ x ^ a * y ^ b = 1) ∨
  (∀ x y : G, x ∈ S → y ∈ S → x * y = y * x)

def comm {G : Type*} [Group G] (x y : G) : G := x * y * x⁻¹ * y⁻¹

def w3 {G : Type*} [Group G] (x y : G) : G :=
  comm (comm (comm x y) (comm (x * x) y)) (comm (comm x y) (comm x (y * y)))

def Z2Indep {G : Type*} [Group G] (x y : G) : Prop :=
  x * y = y * x ∧ ∀ a b : ℤ, x ^ a * y ^ b = 1 → a = 0 ∧ b = 0

def Z3Indep {G : Type*} [Group G] (x y z : G) : Prop :=
  x * y = y * x ∧ x * z = z * x ∧ y * z = z * y ∧
    ∀ a b c : ℤ, x ^ a * y ^ b * z ^ c = 1 → a = 0 ∧ b = 0 ∧ c = 0

private lemma comm_inv_left {G : Type*} [Group G] {a g : G} (h : a * g = g * a) :
    a⁻¹ * g = g * a⁻¹ := by
  calc a⁻¹ * g = a⁻¹ * (g * a) * a⁻¹ := by group
    _ = a⁻¹ * (a * g) * a⁻¹ := by rw [h]
    _ = g * a⁻¹ := by group

private lemma comm_comm_right {G : Type*} [Group G] {a b g : G}
    (ha : a * g = g * a) (hb : b * g = g * b) :
    comm a b * g = g * comm a b := by
  have hai := comm_inv_left ha
  have hbi := comm_inv_left hb
  unfold comm
  calc a * b * a⁻¹ * b⁻¹ * g = a * b * a⁻¹ * (b⁻¹ * g) := by group
    _ = a * b * (a⁻¹ * g) * b⁻¹ := by rw [hbi]; group
    _ = a * (b * g) * a⁻¹ * b⁻¹ := by rw [hai]; group
    _ = (a * g) * b * a⁻¹ * b⁻¹ := by rw [hb]; group
    _ = g * (a * b * a⁻¹ * b⁻¹) := by rw [ha]; group

private lemma noZ2OrAbelian_of_free {G : Type} [Group G] {S : Subgroup G} {α : Type}
    (e : ↥S ≃* FreeGroup α) : NoZ2OrAbelian S := by
  classical
  left
  intro x y hx hy hxy
  have hcomm : e ⟨x, hx⟩ * e ⟨y, hy⟩ = e ⟨y, hy⟩ * e ⟨x, hx⟩ := by
    rw [← map_mul, ← map_mul]
    exact congrArg e (Subtype.ext hxy)
  obtain ⟨a, b, hne, hrel⟩ := freeGroup_comm_dependent
    ((e ⟨x, hx⟩).toWord.length + (e ⟨y, hy⟩).toWord.length)
    (e ⟨x, hx⟩) (e ⟨y, hy⟩) le_rfl hcomm
  refine ⟨a, b, hne, ?_⟩
  have h1 : e (⟨x, hx⟩ ^ a * ⟨y, hy⟩ ^ b) = 1 := by
    simpa [map_mul, map_zpow] using hrel
  have h2 : (⟨x, hx⟩ : ↥S) ^ a * (⟨y, hy⟩ : ↥S) ^ b = 1 := e.injective (by simpa using h1)
  exact congrArg Subtype.val h2

private lemma noZ2OrAbelian_of_abelian {G : Type} [Group G] {S : Subgroup G}
    (hab : ∀ a b : ↥S, a * b = b * a) : NoZ2OrAbelian S := by
  right
  intro x y hx hy
  exact congrArg Subtype.val (hab ⟨x, hx⟩ ⟨y, hy⟩)

private lemma noZ2OrAbelian_mono {G : Type*} [Group G] {S₁ S₂ : Subgroup G}
    (hle : S₁ ≤ S₂) (h : NoZ2OrAbelian S₂) : NoZ2OrAbelian S₁ := by
  rcases h with hno | hab
  · exact Or.inl fun x y hx hy => hno x y (hle hx) (hle hy)
  · exact Or.inr fun x y hx hy => hab x y (hle hx) (hle hy)

private lemma not_noZ2OrAbelian_of_z2_and_noncomm {G : Type*} [Group G] {S : Subgroup G}
    {x y u v : G} (hx : x ∈ S) (hy : y ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (hz2 : Z2Indep x y) (hnc : u * v ≠ v * u) : ¬ NoZ2OrAbelian S := by
  rintro (hno | hab)
  · obtain ⟨a, b, hne, hrel⟩ := hno x y hx hy hz2.1
    obtain ⟨ha, hb⟩ := hz2.2 a b hrel
    rcases hne with h | h <;> exact h (by assumption)
  · exact hnc (hab u v hu hv)

private lemma not_index2_noZ2OrAbelian {G : Type*} [Group G] {S E : Subgroup G}
    (hsq : ∀ g ∈ S, g * g ∈ E) (hcommE : ∀ g ∈ S, ∀ h ∈ S, comm g h ∈ E)
    (hE : NoZ2OrAbelian E)
    {x y u v : G} (hx : x ∈ S) (hy : y ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (hz2 : Z2Indep x y) (hw3 : w3 u v ≠ 1) : False := by
  rcases hE with hno | hab
  · have hxx : x * x ∈ E := hsq x hx
    have hyy : y * y ∈ E := hsq y hy
    have hxy2 : (x * x) * (y * y) = (y * y) * (x * x) := by
      have hc : Commute x y := hz2.1
      exact ((hc.pow_left 2).pow_right 2).eq |> fun h => by simpa [sq] using h
    obtain ⟨a, b, hne, hrel⟩ := hno (x * x) (y * y) hxx hyy hxy2
    have hrel' : x ^ (2 * a) * y ^ (2 * b) = 1 := by
      have hx2 : (x * x) ^ a = x ^ (2 * a) := by rw [← zpow_two, ← zpow_mul]
      have hy2 : (y * y) ^ b = y ^ (2 * b) := by rw [← zpow_two, ← zpow_mul]
      rw [← hx2, ← hy2]; exact hrel
    obtain ⟨ha, hb⟩ := hz2.2 (2 * a) (2 * b) hrel'
    rcases hne with h | h <;> omega
  · have hc1 : comm u v ∈ E := hcommE u hu v hv
    have hc2 : comm (u * u) v ∈ E := hcommE (u * u) (S.mul_mem hu hu) v hv
    have hd1 : comm (comm u v) (comm (u * u) v) = 1 := by
      have h := hab _ _ hc1 hc2
      change comm u v * comm (u * u) v * (comm u v)⁻¹ * (comm (u * u) v)⁻¹ = 1
      rw [h]; group
    have hw : w3 u v = 1 := by
      unfold w3; rw [hd1]; unfold comm; group
    exact hw3 hw

/-! ### Section 3: Barycentric subdivision of a tree and induced action without inversions -/

def subdiv {V : Type*} (T : SimpleGraph V) : SimpleGraph (V ⊕ T.edgeSet) where
  Adj a b := match a, b with
    | Sum.inl v, Sum.inr e => v ∈ (e : Sym2 V)
    | Sum.inr e, Sum.inl v => v ∈ (e : Sym2 V)
    | _, _ => False
  symm := ⟨fun a b h => by cases a <;> cases b <;> exact h⟩
  loopless := ⟨fun a => by cases a <;> simp⟩

private def subdivWalkOfWalk {V : Type*} {T : SimpleGraph V} :
    ∀ {u v : V}, T.Walk u v → (subdiv T).Walk (Sum.inl u) (Sum.inl v)
  | _, _, SimpleGraph.Walk.nil => SimpleGraph.Walk.nil
  | u, _, SimpleGraph.Walk.cons (v := w) h p =>
    SimpleGraph.Walk.cons (show (subdiv T).Adj (Sum.inl u) (Sum.inr ⟨s(u, w), h⟩) from
      Sym2.mem_mk_left u w)
      (SimpleGraph.Walk.cons (show (subdiv T).Adj (Sum.inr ⟨s(u, w), h⟩) (Sum.inl w) from
        Sym2.mem_mk_right u w) (subdivWalkOfWalk p))

private lemma subdiv_connected {V : Type*} {T : SimpleGraph V} (hc : T.Connected) :
    (subdiv T).Connected := by
  have hne : Nonempty V := hc.nonempty
  refine ⟨fun a b => ?_⟩
  have hto : ∀ x : V ⊕ T.edgeSet, ∃ v : V, (subdiv T).Reachable x (Sum.inl v) := by
    rintro (v | ⟨e, he⟩)
    · exact ⟨v, SimpleGraph.Reachable.refl _⟩
    · induction e using Sym2.ind with
      | _ u w =>
        exact ⟨u, SimpleGraph.Adj.reachable
          (show (subdiv T).Adj (Sum.inr ⟨s(u, w), he⟩) (Sum.inl u) from Sym2.mem_mk_left u w)⟩
  obtain ⟨va, ha⟩ := hto a
  obtain ⟨vb, hb⟩ := hto b
  obtain ⟨p⟩ := hc va vb
  exact ha.trans (SimpleGraph.Reachable.trans ⟨subdivWalkOfWalk p⟩ hb.symm)

private lemma subdiv_adj_eq_of_mem {V : Type*} {T : SimpleGraph V} {u v : V} {e : T.edgeSet}
    (hu : u ∈ (e : Sym2 V)) (hv : v ∈ (e : Sym2 V)) (hne : u ≠ v) :
    (e : Sym2 V) = s(u, v) ∧ T.Adj u v := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Sym2.mem_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl hne
    · exact ⟨rfl, he⟩
    · exact ⟨Sym2.eq_swap, he.symm⟩
    · exact absurd rfl hne

private def projectSubdivWalk {V : Type*} {T : SimpleGraph V} :
    ∀ {u v : V} (p : (subdiv T).Walk (Sum.inl u) (Sum.inl v)),
      p.IsTrail → T.Walk u v
  | _, _, SimpleGraph.Walk.nil, _ => SimpleGraph.Walk.nil
  | _, _, SimpleGraph.Walk.cons (v := Sum.inl _) h1 _, _ => False.elim h1
  | _, _, SimpleGraph.Walk.cons (v := Sum.inr _) _
      (SimpleGraph.Walk.cons (v := Sum.inr _) h2 _), _ => False.elim h2
  | u, _, SimpleGraph.Walk.cons (v := Sum.inr _) h1
      (SimpleGraph.Walk.cons (v := Sum.inl w) h2 r), htr =>
    have hne : u ≠ w := by
      intro heq; subst heq
      have hnd := htr.edges_nodup
      simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd
      exact hnd.1 (Or.inl Sym2.eq_swap)
    SimpleGraph.Walk.cons (subdiv_adj_eq_of_mem h1 h2 hne).2
      (projectSubdivWalk r htr.of_cons.of_cons)

private def filterInl {V W : Type*} : List (V ⊕ W) → List V :=
  List.filterMap (fun x => match x with | Sum.inl v => some v | Sum.inr _ => none)

private def filterInr {V W : Type*} : List (V ⊕ W) → List W :=
  List.filterMap (fun x => match x with | Sum.inr e => some e | Sum.inl _ => none)

private lemma projectSubdivWalk_props {V : Type*} {T : SimpleGraph V} :
    ∀ {u v : V} (p : (subdiv T).Walk (Sum.inl u) (Sum.inl v)) (htr : p.IsTrail),
      (projectSubdivWalk p htr).length * 2 = p.length ∧
      (projectSubdivWalk p htr).support = filterInl p.support ∧
      (∀ f ∈ (projectSubdivWalk p htr).edges,
        ∃ hf : f ∈ T.edgeSet, (⟨f, hf⟩ : T.edgeSet) ∈ filterInr p.support)
  | _, _, SimpleGraph.Walk.nil, _ =>
    ⟨by simp [projectSubdivWalk], by simp [projectSubdivWalk, filterInl],
      fun _ h => by simp [projectSubdivWalk] at h⟩
  | _, _, SimpleGraph.Walk.cons (v := Sum.inl _) h1 _, _ => False.elim h1
  | _, _, SimpleGraph.Walk.cons (v := Sum.inr _) _
      (SimpleGraph.Walk.cons (v := Sum.inr _) h2 _), _ => False.elim h2
  | u, _, SimpleGraph.Walk.cons (v := Sum.inr e) h1
      (SimpleGraph.Walk.cons (v := Sum.inl w) h2 r), htr => by
    have ih := projectSubdivWalk_props r htr.of_cons.of_cons
    have hne : u ≠ w := by
      intro heq; subst heq
      have hnd := htr.edges_nodup
      simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd
      exact hnd.1 (Or.inl Sym2.eq_swap)
    have he_eq : (e : Sym2 V) = s(u, w) := (subdiv_adj_eq_of_mem h1 h2 hne).1
    refine ⟨?_, ?_, ?_⟩
    · simp only [projectSubdivWalk, SimpleGraph.Walk.length_cons]
      omega
    · simp only [projectSubdivWalk, SimpleGraph.Walk.support_cons, filterInl,
        List.filterMap_cons]
      exact congrArg (u :: ·) ih.2.1
    · intro f hf
      simp only [projectSubdivWalk, SimpleGraph.Walk.edges_cons, List.mem_cons] at hf
      rcases hf with rfl | hf
      · refine ⟨(subdiv_adj_eq_of_mem h1 h2 hne).2, ?_⟩
        have he' : (⟨s(u, w), (subdiv_adj_eq_of_mem h1 h2 hne).2⟩ : T.edgeSet) = e :=
          Subtype.ext he_eq.symm
        rw [he']
        simp [filterInr]
      · obtain ⟨hfT, hmem⟩ := ih.2.2 f hf
        refine ⟨hfT, ?_⟩
        simp only [SimpleGraph.Walk.support_cons, filterInr, List.filterMap_cons]
        exact List.mem_cons_of_mem e hmem

private lemma projectSubdivWalk_isTrail {V : Type*} {T : SimpleGraph V} :
    ∀ {u v : V} (p : (subdiv T).Walk (Sum.inl u) (Sum.inl v)) (htr : p.IsTrail),
      (filterInr p.support).Nodup → (projectSubdivWalk p htr).IsTrail
  | _, _, SimpleGraph.Walk.nil, _, _ => by
    simp only [projectSubdivWalk]
    exact SimpleGraph.Walk.IsTrail.nil
  | _, _, SimpleGraph.Walk.cons (v := Sum.inl _) h1 _, _, _ => False.elim h1
  | _, _, SimpleGraph.Walk.cons (v := Sum.inr _) _
      (SimpleGraph.Walk.cons (v := Sum.inr _) h2 _), _, _ => False.elim h2
  | u, _, SimpleGraph.Walk.cons (v := Sum.inr e) h1
      (SimpleGraph.Walk.cons (v := Sum.inl w) h2 r), htr, hnd => by
    have hne : u ≠ w := by
      intro heq; subst heq
      have hnd' := htr.edges_nodup
      simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd'
      exact hnd'.1 (Or.inl Sym2.eq_swap)
    have he_eq : (e : Sym2 V) = s(u, w) := (subdiv_adj_eq_of_mem h1 h2 hne).1
    simp only [SimpleGraph.Walk.support_cons, filterInr, List.filterMap_cons,
      List.nodup_cons] at hnd
    have ihr := projectSubdivWalk_isTrail r htr.of_cons.of_cons hnd.2
    rw [SimpleGraph.Walk.isTrail_def] at ihr ⊢
    simp only [projectSubdivWalk, SimpleGraph.Walk.edges_cons, List.nodup_cons]
    refine ⟨?_, ihr⟩
    intro hmem
    obtain ⟨hfT, hmem'⟩ := (projectSubdivWalk_props r htr.of_cons.of_cons).2.2 _ hmem
    have he' : (⟨s(u, w), hfT⟩ : T.edgeSet) = e := Subtype.ext he_eq.symm
    rw [he'] at hmem'
    exact hnd.1 hmem'

private lemma nodup_filterInl {V W : Type*} {l : List (V ⊕ W)} (h : l.Nodup) :
    (filterInl l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
    rw [List.nodup_cons] at h
    cases a with
    | inr _ => exact ih h.2
    | inl v =>
      simp only [filterInl, List.filterMap_cons, List.nodup_cons]
      refine ⟨?_, ih h.2⟩
      intro hm
      rw [List.mem_filterMap] at hm
      obtain ⟨x, hx, hxv⟩ := hm
      cases x with
      | inr _ => simp at hxv
      | inl w =>
        simp only [Option.some.injEq] at hxv
        subst hxv
        exact h.1 hx

private lemma nodup_filterInr {V W : Type*} {l : List (V ⊕ W)} (h : l.Nodup) :
    (filterInr l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
    rw [List.nodup_cons] at h
    cases a with
    | inl _ => exact ih h.2
    | inr e =>
      simp only [filterInr, List.filterMap_cons, List.nodup_cons]
      refine ⟨?_, ih h.2⟩
      intro hm
      rw [List.mem_filterMap] at hm
      obtain ⟨x, hx, hxe⟩ := hm
      cases x with
      | inl _ => simp at hxe
      | inr f =>
        simp only [Option.some.injEq] at hxe
        subst hxe
        exact h.1 hx

private lemma subdiv_no_cycle_inl {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u : V} (p : (subdiv T).Walk (Sum.inl u) (Sum.inl u)) (hp : p.IsCycle) : False := by
  have hsup : p.support = Sum.inl u :: p.support.tail := by
    cases p with
    | nil => exact absurd rfl hp.ne_nil
    | cons _ _ => rfl
  have hnd_inr : (filterInr p.support).Nodup := by
    rw [hsup]
    change (filterInr p.support.tail).Nodup
    exact nodup_filterInr hp.support_nodup
  have htr := projectSubdivWalk_isTrail p hp.isTrail hnd_inr
  have hprops := projectSubdivWalk_props p hp.isTrail
  have hne : projectSubdivWalk p hp.isTrail ≠ SimpleGraph.Walk.nil := by
    intro hnil
    have hlen3 := hp.three_le_length
    rw [hnil, SimpleGraph.Walk.length_nil] at hprops
    omega
  have hnd_tail : (projectSubdivWalk p hp.isTrail).support.tail.Nodup := by
    rw [hprops.2.1, hsup]
    change (u :: filterInl p.support.tail).tail.Nodup
    exact nodup_filterInl hp.support_nodup
  exact hT.isAcyclic (projectSubdivWalk p hp.isTrail) ⟨⟨htr, hne⟩, hnd_tail⟩

private lemma subdiv_isTree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) :
    (subdiv T).IsTree := by
  classical
  refine ⟨subdiv_connected hT.connected, ?_⟩
  intro a p hp
  cases a with
  | inl u => exact subdiv_no_cycle_inl hT p hp
  | inr e =>
    cases p with
    | nil => exact hp.ne_nil rfl
    | @cons _ b _ h1 q =>
      cases b with
      | inr _ => exact False.elim h1
      | inl u =>
        have hmem : Sum.inl u ∈ (SimpleGraph.Walk.cons h1 q).support := by
          simp [SimpleGraph.Walk.support_cons]
        exact subdiv_no_cycle_inl hT ((SimpleGraph.Walk.cons h1 q).rotate (Sum.inl u) hmem)
          (hp.rotate hmem)

/-- Action of `G` on `V ⊕ T.edgeSet` induced by an adjacency-preserving `MulAction G V`. -/
def subdivSmul {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    (hact : ∀ (g : G) (u v : V), T.Adj u v → T.Adj (g • u) (g • v))
    (g : G) (x : V ⊕ T.edgeSet) : V ⊕ T.edgeSet :=
  match x with
  | Sum.inl v => Sum.inl (g • v)
  | Sum.inr e => Sum.inr ⟨Sym2.map (g • ·) e.1, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v => exact hact g u v he⟩

def subdivAction {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    (hact : ∀ (g : G) (u v : V), T.Adj u v → T.Adj (g • u) (g • v)) :
    MulAction G (V ⊕ T.edgeSet) where
  smul := subdivSmul hact
  one_smul x := by
    cases x with
    | inl v => exact congrArg Sum.inl (one_smul G v)
    | inr e =>
      rcases e with ⟨e, he⟩
      apply congrArg Sum.inr
      apply Subtype.ext
      induction e using Sym2.ind with
      | _ u v => change s((1 : G) • u, (1 : G) • v) = s(u, v); simp
  mul_smul g h x := by
    cases x with
    | inl v => exact congrArg Sum.inl (mul_smul g h v)
    | inr e =>
      rcases e with ⟨e, he⟩
      apply congrArg Sum.inr
      apply Subtype.ext
      induction e using Sym2.ind with
      | _ u v => change s((g * h) • u, (g * h) • v) = s(g • (h • u), g • (h • v)); simp [mul_smul]

private lemma subdivAction_adj {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    (hact : ∀ (g : G) (u v : V), T.Adj u v → T.Adj (g • u) (g • v))
    (g : G) {a b : V ⊕ T.edgeSet} (h : (subdiv T).Adj a b) :
    letI := subdivAction hact
    (subdiv T).Adj (g • a) (g • b) := by
  cases a with
  | inl v =>
    cases b with
    | inl _ => exact False.elim h
    | inr e =>
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u w =>
        change g • v ∈ Sym2.map (g • ·) s(u, w)
        change v ∈ s(u, w) at h
        rw [Sym2.map_mk, Sym2.mem_iff]
        rw [Sym2.mem_iff] at h
        rcases h with rfl | rfl <;> simp
  | inr e =>
    cases b with
    | inr _ => exact False.elim h
    | inl v =>
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u w =>
        change g • v ∈ Sym2.map (g • ·) s(u, w)
        change v ∈ s(u, w) at h
        rw [Sym2.map_mk, Sym2.mem_iff]
        rw [Sym2.mem_iff] at h
        rcases h with rfl | rfl <;> simp

private lemma subdivAction_no_inversion {G V : Type*} [Group G] {T : SimpleGraph V}
    [MulAction G V]
    (hact : ∀ (g : G) (u v : V), T.Adj u v → T.Adj (g • u) (g • v))
    (g : G) {a b : V ⊕ T.edgeSet} (h : (subdiv T).Adj a b) :
    letI := subdivAction hact
    ¬ (g • a = b ∧ g • b = a) := by
  cases a <;> cases b <;> intro ⟨h1, _⟩
  · exact False.elim h
  · change Sum.inl _ = Sum.inr _ at h1; cases h1
  · change Sum.inr _ = Sum.inl _ at h1; cases h1
  · exact False.elim h

private lemma subdivAction_edge_stab_le {G V : Type*} [Group G] {T : SimpleGraph V}
    [MulAction G V]
    (hact : ∀ (g : G) (u v : V), T.Adj u v → T.Adj (g • u) (g • v))
    {a b : V ⊕ T.edgeSet} (h : (subdiv T).Adj a b) :
    letI := subdivAction hact
    ∃ u v : V, T.Adj u v ∧
      (MulAction.stabilizer G a ⊓ MulAction.stabilizer G b) ≤
        (MulAction.stabilizer G u ⊓ MulAction.stabilizer G v) := by
  have hhelper : ∀ (u : V) (e : T.edgeSet) (hu : u ∈ (e : Sym2 V)),
      letI := subdivAction hact
      ∃ v : V, T.Adj u v ∧
        (MulAction.stabilizer G (Sum.inl u : V ⊕ T.edgeSet) ⊓
          MulAction.stabilizer G (Sum.inr e : V ⊕ T.edgeSet)) ≤
          (MulAction.stabilizer G u ⊓ MulAction.stabilizer G v) := by
    intro u ⟨e, he⟩ hu
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Sym2.mem_iff] at hu
      rcases hu with rfl | rfl
      · refine ⟨y, he, fun g ⟨hgu, hge⟩ => ?_⟩
        have hgu' : g • u = u := Sum.inl.inj hgu
        have hge' : s(g • u, g • y) = s(u, y) := by
          have := congrArg Subtype.val (Sum.inr.inj hge)
          simpa [subdivAction, subdivSmul] using this
        rw [hgu', Sym2.eq_iff] at hge'
        refine ⟨hgu', ?_⟩
        rcases hge' with ⟨_, hy⟩ | ⟨huy, _⟩
        · exact hy
        · exact absurd huy (show T.Adj u y from he).ne
      · refine ⟨x, he.symm, fun g ⟨hgu, hge⟩ => ?_⟩
        have hgu' : g • u = u := Sum.inl.inj hgu
        have hge' : s(g • x, g • u) = s(x, u) := by
          have := congrArg Subtype.val (Sum.inr.inj hge)
          simpa [subdivAction, subdivSmul] using this
        rw [hgu', Sym2.eq_iff] at hge'
        refine ⟨hgu', ?_⟩
        rcases hge' with ⟨hx, _⟩ | ⟨_, hux⟩
        · exact hx
        · exact absurd hux.symm (show T.Adj x u from he).ne
  cases a with
  | inl u =>
    cases b with
    | inl _ => exact False.elim h
    | inr e =>
      obtain ⟨v, huv, hle⟩ := hhelper u e h
      exact ⟨u, v, huv, hle⟩
  | inr e =>
    cases b with
    | inr _ => exact False.elim h
    | inl u =>
      obtain ⟨v, huv, hle⟩ := hhelper u e h
      exact ⟨u, v, huv, by rw [inf_comm]; exact hle⟩

private lemma subdivAction_inr_index2 {G V : Type*} [Group G] {T : SimpleGraph V}
    [MulAction G V]
    (hact : ∀ (g : G) (u v : V), T.Adj u v → T.Adj (g • u) (g • v))
    (e : T.edgeSet) :
    letI := subdivAction hact
    ∃ u v : V, T.Adj u v ∧
      (∀ g ∈ MulAction.stabilizer G (Sum.inr e : V ⊕ T.edgeSet),
        g * g ∈ MulAction.stabilizer G u ⊓ MulAction.stabilizer G v) ∧
      (∀ g ∈ MulAction.stabilizer G (Sum.inr e : V ⊕ T.edgeSet),
        ∀ h ∈ MulAction.stabilizer G (Sum.inr e : V ⊕ T.edgeSet),
        comm g h ∈ MulAction.stabilizer G u ⊓ MulAction.stabilizer G v) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hact_uv : ∀ g : G,
        subdivSmul hact g (Sum.inr ⟨s(u, v), he⟩) = Sum.inr ⟨s(u, v), he⟩ →
        (g • u = u ∧ g • v = v) ∨ (g • u = v ∧ g • v = u) := by
      intro g hg
      have hge' : s(g • u, g • v) = s(u, v) := by
        have := congrArg Subtype.val (Sum.inr.inj hg)
        simpa [subdivSmul] using this
      exact Sym2.eq_iff.mp hge'
    refine ⟨u, v, he, ?_, ?_⟩
    · intro g hg
      rcases hact_uv g hg with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact ⟨by simp [mul_smul, hu], by simp [mul_smul, hv]⟩
      · exact ⟨by simp [mul_smul, hu, hv], by simp [mul_smul, hu, hv]⟩
    · intro g hg h hh
      rcases hact_uv g hg with ⟨hgu, hgv⟩ | ⟨hgu, hgv⟩ <;>
      rcases hact_uv h hh with ⟨hhu, hhv⟩ | ⟨hhu, hhv⟩
      · have hgiu : g⁻¹ • u = u := by rw [inv_smul_eq_iff, hgu]
        have hgiv : g⁻¹ • v = v := by rw [inv_smul_eq_iff, hgv]
        have hhiu : h⁻¹ • u = u := by rw [inv_smul_eq_iff, hhu]
        have hhiv : h⁻¹ • v = v := by rw [inv_smul_eq_iff, hhv]
        exact ⟨by simp [comm, mul_smul, hgu, hhu, hgiu, hhiu],
               by simp [comm, mul_smul, hgv, hhv, hgiv, hhiv]⟩
      · have hgiu : g⁻¹ • u = u := by rw [inv_smul_eq_iff, hgu]
        have hgiv : g⁻¹ • v = v := by rw [inv_smul_eq_iff, hgv]
        have hhiu : h⁻¹ • u = v := by rw [inv_smul_eq_iff, hhv]
        have hhiv : h⁻¹ • v = u := by rw [inv_smul_eq_iff, hhu]
        exact ⟨by simp [comm, mul_smul, hgu, hgv, hhu, hhv, hgiu, hgiv, hhiu, hhiv],
               by simp [comm, mul_smul, hgu, hgv, hhu, hhv, hgiu, hgiv, hhiu, hhiv]⟩
      · have hgiu : g⁻¹ • u = v := by rw [inv_smul_eq_iff, hgv]
        have hgiv : g⁻¹ • v = u := by rw [inv_smul_eq_iff, hgu]
        have hhiu : h⁻¹ • u = u := by rw [inv_smul_eq_iff, hhu]
        have hhiv : h⁻¹ • v = v := by rw [inv_smul_eq_iff, hhv]
        exact ⟨by simp [comm, mul_smul, hgu, hgv, hhu, hhv, hgiu, hgiv, hhiu, hhiv],
               by simp [comm, mul_smul, hgu, hgv, hhu, hhv, hgiu, hgiv, hhiu, hhiv]⟩
      · have hgiu : g⁻¹ • u = v := by rw [inv_smul_eq_iff, hgv]
        have hgiv : g⁻¹ • v = u := by rw [inv_smul_eq_iff, hgu]
        have hhiu : h⁻¹ • u = v := by rw [inv_smul_eq_iff, hhv]
        have hhiv : h⁻¹ • v = u := by rw [inv_smul_eq_iff, hhu]
        exact ⟨by simp [comm, mul_smul, hgu, hgv, hhu, hhv, hgiu, hgiv, hhiu, hhiv],
               by simp [comm, mul_smul, hgu, hgv, hhu, hhv, hgiu, hgiv, hhiu, hhiv]⟩

/-! ### Section 4: Tree paths, distances, convexity, Helly, and Bass-Serre lemmas -/

noncomputable def tpath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    T.Walk u v :=
  (hT.existsUnique_path u v).exists.choose

private lemma tpath_isPath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    (tpath hT u v).IsPath :=
  (hT.existsUnique_path u v).exists.choose_spec

private lemma tpath_eq {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    {p : T.Walk u v} (hp : p.IsPath) : p = tpath hT u v :=
  (hT.existsUnique_path u v).unique hp (tpath_isPath hT u v)

noncomputable def tdist {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u v : V) : ℕ :=
  (tpath hT u v).length

private lemma tdist_self {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u : V) :
    tdist hT u u = 0 := by
  unfold tdist
  rw [← tpath_eq hT SimpleGraph.Walk.IsPath.nil]
  rfl

private lemma tdist_eq_zero_iff {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    tdist hT u v = 0 ↔ u = v := by
  constructor
  · intro h
    exact SimpleGraph.Walk.eq_of_length_eq_zero h
  · rintro rfl; exact tdist_self hT u

private lemma tdist_comm {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    tdist hT u v = tdist hT v u := by
  unfold tdist
  rw [← tpath_eq hT (tpath_isPath hT v u).reverse, SimpleGraph.Walk.length_reverse]

private lemma tdist_adj {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    (h : T.Adj u v) : tdist hT u v = 1 := by
  unfold tdist
  have hp : (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil).IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp [h.ne]
  rw [← tpath_eq hT hp]; rfl

private lemma walk_getVert_append_left {V : Type*} {T : SimpleGraph V} {u m v : V}
    (p : T.Walk u m) (q : T.Walk m v) {i : ℕ} (hi : i ≤ p.length) :
    (p.append q).getVert i = p.getVert i := by
  rw [SimpleGraph.Walk.getVert_append]
  split_ifs with h
  · rfl
  · have heq : i = p.length := by omega
    subst heq
    simp [p.getVert_length, q.getVert_zero]

private lemma walk_getVert_append_right {V : Type*} {T : SimpleGraph V} {u m v : V}
    (p : T.Walk u m) (q : T.Walk m v) {i : ℕ} (hi : p.length ≤ i) :
    (p.append q).getVert i = q.getVert (i - p.length) := by
  rw [SimpleGraph.Walk.getVert_append, if_neg (by omega)]

private lemma walk_getVert_concat_le {V : Type*} {T : SimpleGraph V} {u v w : V}
    (p : T.Walk u v) (h : T.Adj v w) {i : ℕ} (hi : i ≤ p.length) :
    (p.concat h).getVert i = p.getVert i := by
  rw [SimpleGraph.Walk.concat_eq_append, walk_getVert_append_left _ _ hi]

abbrev smulHom {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    (hact : ∀ (g : G) (u v : V), T.Adj u v → T.Adj (g • u) (g • v)) (g : G) : T →g T where
  toFun v := g • v
  map_rel' := hact g _ _

private lemma map_smul_isPath {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    (hact : ∀ (g : G) (u v : V), T.Adj u v → T.Adj (g • u) (g • v))
    (g : G) {u v : V} {p : T.Walk u v} (hp : p.IsPath) :
    (p.map (smulHom hact g)).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
  exact hp.support_nodup.map (MulAction.injective g)

private lemma map_tpath_smul {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    (hT : T.IsTree) (hact : ∀ (g : G) (u v : V), T.Adj u v → T.Adj (g • u) (g • v))
    (g : G) (u v : V) :
    (tpath hT u v).map (smulHom hact g) = tpath hT (g • u) (g • v) :=
  tpath_eq hT (map_smul_isPath hact g (tpath_isPath hT u v))

private lemma tdist_smul {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    (hT : T.IsTree) (hact : ∀ (g : G) (u v : V), T.Adj u v → T.Adj (g • u) (g • v))
    (g : G) (u v : V) :
    tdist hT (g • u) (g • v) = tdist hT u v := by
  unfold tdist
  rw [← map_tpath_smul hT hact g u v]
  exact SimpleGraph.Walk.length_map _ _

private lemma isPath_append_of_inter_eq {V : Type*} {T : SimpleGraph V} {u m v : V}
    {p : T.Walk u m} {q : T.Walk m v} (hp : p.IsPath) (hq : q.IsPath)
    (hint : ∀ x, x ∈ p.support → x ∈ q.support → x = m) :
    (p.append q).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
  have hndp := hp.support_nodup
  have hndq := hq.support_nodup
  have hqsup : q.support = m :: q.support.tail := by
    cases q <;> rfl
  rw [hqsup, List.nodup_cons] at hndq
  rw [List.nodup_append]
  refine ⟨hndp, hndq.2, ?_⟩
  intro x hxp y hyq hxy
  subst hxy
  have hxq : x ∈ q.support := by rw [hqsup]; exact List.mem_cons_of_mem _ hyq
  have hxm : x = m := hint x hxp hxq
  subst hxm
  exact hndq.1 hyq

private lemma isPath_cons_of_ne_getVert_one {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {a b c : V} (hab : T.Adj a b) {p : T.Walk b c} (hp : p.IsPath)
    (hnb : p.length = 0 ∨ a ≠ p.getVert 1) :
    (SimpleGraph.Walk.cons hab p).IsPath := by
  classical
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons]
  refine ⟨?_, hp.support_nodup⟩
  intro ha
  set q := p.takeUntil a ha
  have hq : q.IsPath := hp.takeUntil ha
  have hq_ne_zero : q.length ≠ 0 :=
    fun h0 => hab.ne (SimpleGraph.Walk.eq_of_length_eq_zero h0).symm
  have hq_ne_one : q.length ≠ 1 := by
    intro h1
    rcases hnb with hp0 | hne1
    · cases p with
      | nil =>
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at ha
        exact hab.ne ha
      | cons _ _ => simp at hp0
    · have hspec := p.take_spec ha
      have hgv : q.getVert 1 = p.getVert 1 := by
        rw [← hspec, walk_getVert_append_left _ _ (by change 1 ≤ q.length; omega)]
      have hql : q.getVert 1 = a := by rw [← h1, SimpleGraph.Walk.getVert_length]
      exact hne1 (hql.symm.trans hgv)
  have hq_ge2 : 2 ≤ q.length := by omega
  have hcyc : (SimpleGraph.Walk.cons hab q).IsCycle := by
    refine ⟨⟨?_, by intro h; cases h⟩, ?_⟩
    · rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_cons, List.nodup_cons]
      refine ⟨?_, hq.isTrail.edges_nodup⟩
      intro hmem
      rcases hq_eq : q with _ | ⟨hbd, r⟩
      · rw [hq_eq] at hq_ge2; simp at hq_ge2
      · rw [hq_eq] at hmem hq hq_ge2
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
        rcases hmem with hfirst | hrest
        · rw [Sym2.eq_iff] at hfirst
          rcases hfirst with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hab.ne h1
          · subst h1
            have ha_end : a ∈ r.support := SimpleGraph.Walk.end_mem_support r
            have hnd := hq.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            cases r with
            | nil => simp at hq_ge2
            | cons h' r' =>
              simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
              exact hnd.2.1 (SimpleGraph.Walk.end_mem_support r')
        · have hb_r : b ∈ r.support :=
            SimpleGraph.Walk.snd_mem_support_of_mem_edges r hrest
          have hnd := hq.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 hb_r
    · simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
      exact hq.support_nodup
  exact hT.isAcyclic _ hcyc

private lemma isPath_of_no_backtrack {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) :
    ∀ {u v : V} (w : T.Walk u v),
      (∀ i, i + 2 ≤ w.length → w.getVert i ≠ w.getVert (i + 2)) → w.IsPath
  | _, _, SimpleGraph.Walk.nil, _ => SimpleGraph.Walk.IsPath.nil
  | _, _, SimpleGraph.Walk.cons h p, hnb => by
    have hp : p.IsPath := isPath_of_no_backtrack hT p (fun i hi => by
      have := hnb (i + 1) (by simp only [SimpleGraph.Walk.length_cons]; omega)
      simpa [SimpleGraph.Walk.getVert_cons_succ] using this)
    apply isPath_cons_of_ne_getVert_one hT h hp
    by_cases h0 : p.length = 0
    · exact Or.inl h0
    · right
      have := hnb 0 (by simp only [SimpleGraph.Walk.length_cons]; omega)
      simpa [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_cons_succ] using this

private lemma tdist_le_walk_length {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) :
    ∀ {u v : V} (w : T.Walk u v), tdist hT u v ≤ w.length := by
  classical
  intro u v w
  have h1 : w.toPath.1 = tpath hT u v := tpath_eq hT w.toPath.2
  have h2 : w.toPath.1.length ≤ w.length := SimpleGraph.Walk.length_bypass_le_length w
  unfold tdist; rw [← h1]; exact h2

private lemma tdist_triangle {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u v w : V) :
    tdist hT u w ≤ tdist hT u v + tdist hT v w := by
  have h := tdist_le_walk_length hT ((tpath hT u v).append (tpath hT v w))
  rw [SimpleGraph.Walk.length_append] at h
  exact h

private lemma tdist_getVert_path {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    {p : T.Walk u v} (hp : p.IsPath) {i j : ℕ} (hi : i ≤ j) (hj : j ≤ p.length) :
    tdist hT (p.getVert i) (p.getVert j) = j - i := by
  have hstep : ∀ a b : ℕ, a ≤ b → b ≤ p.length →
      tdist hT (p.getVert a) (p.getVert b) ≤ b - a := by
    intro a b hab hb
    induction b, hab using Nat.le_induction with
    | base => simp [tdist_self]
    | succ k hak ih =>
      have hk : k < p.length := by omega
      have h1 := tdist_triangle hT (p.getVert a) (p.getVert k) (p.getVert (k + 1))
      have h2 : tdist hT (p.getVert k) (p.getVert (k + 1)) = 1 :=
        tdist_adj hT (p.adj_getVert_succ hk)
      have ih' := ih (by omega)
      omega
  have h0i := hstep 0 i (Nat.zero_le i) (by omega)
  have hij := hstep i j hi hj
  have hjl := hstep j p.length hj le_rfl
  have htot : p.length = tdist hT (p.getVert 0) (p.getVert p.length) := by
    rw [p.getVert_zero, p.getVert_length]
    unfold tdist; rw [tpath_eq hT hp]
  have htri1 := tdist_triangle hT (p.getVert 0) (p.getVert i) (p.getVert p.length)
  have htri2 := tdist_triangle hT (p.getVert i) (p.getVert j) (p.getVert p.length)
  omega

private lemma exists_first_mem_support {V : Type*} [DecidableEq V] {T : SimpleGraph V} {S : Set V} :
    ∀ {u v : V} (q : T.Walk u v), v ∈ S →
      ∃ m : V, ∃ hm : m ∈ q.support, m ∈ S ∧
        ∀ x ∈ (q.takeUntil m hm).support, x ∈ S → x = m
  | u, _, SimpleGraph.Walk.nil, hv =>
    ⟨u, SimpleGraph.Walk.start_mem_support _, hv, fun x hx _ => by
      have hsub := SimpleGraph.Walk.support_takeUntil_subset_support SimpleGraph.Walk.nil
        (SimpleGraph.Walk.start_mem_support _) hx
      simpa using hsub⟩
  | a, _, SimpleGraph.Walk.cons hab r, hv => by
    by_cases ha : a ∈ S
    · refine ⟨a, SimpleGraph.Walk.start_mem_support _, ha, fun x hx _ => ?_⟩
      simp only [SimpleGraph.Walk.takeUntil, ↓reduceDIte, SimpleGraph.Walk.support_nil,
        List.mem_singleton] at hx
      exact hx
    · obtain ⟨m, hm, hmS, hfirst⟩ := exists_first_mem_support r hv
      have hm' : m ∈ (SimpleGraph.Walk.cons hab r).support := List.mem_cons_of_mem a hm
      refine ⟨m, hm', hmS, fun x hx hxS => ?_⟩
      have hne : a ≠ m := fun heq => ha (heq ▸ hmS)
      have htake : (SimpleGraph.Walk.cons hab r).takeUntil m hm' =
          SimpleGraph.Walk.cons hab (r.takeUntil m hm) := by
        simp [SimpleGraph.Walk.takeUntil, hne]
      rw [htake, SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact absurd hxS ha
      · exact hfirst x hx hxS

private lemma walk_isPath_copy {V : Type*} {T : SimpleGraph V} {u v u' v' : V}
    {p : T.Walk u v} (hp : p.IsPath) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).IsPath := by
  subst hu; subst hv; exact hp

private lemma walk_length_copy {V : Type*} {T : SimpleGraph V} {u v u' v' : V}
    (p : T.Walk u v) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).length = p.length := by
  subst hu; subst hv; rfl

private lemma walk_getVert_copy {V : Type*} {T : SimpleGraph V} {u v u' v' : V}
    (p : T.Walk u v) (hu : u = u') (hv : v = v') (i : ℕ) :
    (p.copy hu hv).getVert i = p.getVert i := by
  subst hu; subst hv; rfl

def IsConvex {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (S : Set V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∀ x ∈ (tpath hT u v).support, x ∈ S

private lemma isConvex_fix {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    (hT : T.IsTree) (hact : ∀ (g : G) (u v : V), T.Adj u v → T.Adj (g • u) (g • v)) (g : G) :
    IsConvex hT {v : V | g • v = v} := by
  intro u hu v hv x hx
  have hmap : ((tpath hT u v).map (smulHom hact g)).copy hu hv = tpath hT u v :=
    tpath_eq hT (walk_isPath_copy (map_smul_isPath hact g (tpath_isPath hT u v)) hu hv)
  obtain ⟨i, rfl, _⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
  have hgv : (((tpath hT u v).map (smulHom hact g)).copy hu hv).getVert i =
      g • (tpath hT u v).getVert i := by
    rw [walk_getVert_copy, SimpleGraph.Walk.getVert_map]
    rfl
  rw [hmap] at hgv
  exact hgv.symm

private lemma isConvex_inter {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {A B : Set V}
    (hA : IsConvex hT A) (hB : IsConvex hT B) : IsConvex hT (A ∩ B) :=
  fun u hu v hv x hx => ⟨hA u hu.1 v hv.1 x hx, hB u hu.2 v hv.2 x hx⟩

private lemma helly_three {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {A B C : Set V}
    (hA : IsConvex hT A) (hB : IsConvex hT B) (hC : IsConvex hT C)
    (hBC : (B ∩ C).Nonempty) (hCA : (C ∩ A).Nonempty) (hAB : (A ∩ B).Nonempty) :
    (A ∩ B ∩ C).Nonempty := by
  classical
  obtain ⟨a, haB, haC⟩ := hBC
  obtain ⟨b, hbC, hbA⟩ := hCA
  obtain ⟨c, hcA, hcB⟩ := hAB
  set p_ab := tpath hT a b
  set p_cb := tpath hT c b
  obtain ⟨m, hm_ab, hm_cb, hfirst⟩ :=
    exists_first_mem_support (S := {x | x ∈ p_cb.support}) p_ab
      (SimpleGraph.Walk.end_mem_support p_cb)
  have hp_am : (p_ab.takeUntil m hm_ab).IsPath := (tpath_isPath hT a b).takeUntil hm_ab
  have hp_cm : (p_cb.takeUntil m hm_cb).IsPath := (tpath_isPath hT c b).takeUntil hm_cb
  have hpath_ac : ((p_ab.takeUntil m hm_ab).append (p_cb.takeUntil m hm_cb).reverse).IsPath := by
    apply isPath_append_of_inter_eq hp_am hp_cm.reverse
    intro x hx1 hx2
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx2
    exact hfirst x hx1 (SimpleGraph.Walk.support_takeUntil_subset_support p_cb hm_cb hx2)
  have hm_ac : m ∈ (tpath hT a c).support := by
    rw [← tpath_eq hT hpath_ac, SimpleGraph.Walk.support_append]
    exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support _)
  refine ⟨m, ⟨?_, ?_⟩, ?_⟩
  · exact hA c hcA b hbA m hm_cb
  · exact hB a haB c hcB m hm_ac
  · exact hC a haC b hbC m hm_ab

private lemma helly_finset {V ι : Type*} {T : SimpleGraph V} (hT : T.IsTree) [DecidableEq ι]
    (s : Finset ι) (hne : s.Nonempty) (A : ι → Set V)
    (hconv : ∀ i ∈ s, IsConvex hT (A i))
    (hpw : ∀ i ∈ s, ∀ j ∈ s, (A i ∩ A j).Nonempty) :
    (⋂ i ∈ s, A i).Nonempty := by
  induction s using Finset.induction_on generalizing A with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert a t hat ih =>
    by_cases ht : t.Nonempty
    · have hBconv : ∀ i ∈ t, IsConvex hT (A a ∩ A i) := fun i hi =>
        isConvex_inter hT (hconv a (Finset.mem_insert_self a t))
          (hconv i (Finset.mem_insert_of_mem hi))
      have hBpw : ∀ i ∈ t, ∀ j ∈ t, ((A a ∩ A i) ∩ (A a ∩ A j)).Nonempty := by
        intro i hi j hj
        obtain ⟨m, ⟨hma, hmi⟩, hmj⟩ := helly_three hT
          (hconv a (Finset.mem_insert_self a t))
          (hconv i (Finset.mem_insert_of_mem hi))
          (hconv j (Finset.mem_insert_of_mem hj))
          (hpw i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
          (hpw j (Finset.mem_insert_of_mem hj) a (Finset.mem_insert_self a t))
          (hpw a (Finset.mem_insert_self a t) i (Finset.mem_insert_of_mem hi))
        exact ⟨m, ⟨hma, hmi⟩, ⟨hma, hmj⟩⟩
      obtain ⟨v, hv⟩ := ih ht (fun i => A a ∩ A i) hBconv hBpw
      refine ⟨v, ?_⟩
      simp only [Set.mem_iInter, Finset.mem_insert] at hv ⊢
      rintro i (rfl | hi)
      · obtain ⟨j, hj⟩ := ht
        exact (hv j hj).1
      · exact (hv i hi).2
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      obtain ⟨v, hv, _⟩ := hpw a (Finset.mem_insert_self a ∅) a (Finset.mem_insert_self a ∅)
      exact ⟨v, by simpa using hv⟩

/-! ### Section 5: Commuting elliptic, Serre product, Axis & Centralizer, Unique fixed vertex -/

private lemma commuting_elliptic_inter {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    (hT : T.IsTree) (hact : ∀ (g : G) (u v : V), T.Adj u v → T.Adj (g • u) (g • v))
    {x y : G} (hxy : x * y = y * x)
    (hx : ∃ p : V, x • p = p) (hy : ∃ q : V, y • q = q) :
    ∃ v : V, x • v = v ∧ y • v = v := by
  classical
  let P : ℕ → Prop := fun d => ∃ p q : V, x • p = p ∧ y • q = q ∧ tdist hT p q = d
  have hP : ∃ d, P d := by
    obtain ⟨p, hp⟩ := hx; obtain ⟨q, hq⟩ := hy
    exact ⟨tdist hT p q, p, q, hp, hq, rfl⟩
  set d := Nat.find hP
  obtain ⟨p, q, hp, hq, hd⟩ := Nat.find_spec hP
  by_cases hd0 : d = 0
  · have hpq : p = q := (tdist_eq_zero_iff hT p q).mp (hd.trans hd0)
    subst hpq
    exact ⟨p, hp, hq⟩
  · exfalso
    set W := tpath hT p q
    have hWlen : W.length = d := hd
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    set u := W.getVert (d - 1)
    have hyu : y • u ≠ u := by
      intro heq
      have hdu : tdist hT p u = d - 1 := by
        have := tdist_getVert_path hT (tpath_isPath hT p q) (i := 0) (j := d - 1)
          (Nat.zero_le _) (by change d - 1 ≤ W.length; omega)
        simpa [W.getVert_zero] using this
      have hmin : d ≤ d - 1 := Nat.find_min' hP ⟨p, u, hp, heq, hdu⟩
      omega
    have hyp : x • (y • p) = y • p := by
      rw [← mul_smul, hxy, mul_smul, hp]
    set Wy := (W.map (smulHom hact y)).reverse
    have hWy_path : Wy.IsPath := (map_smul_isPath hact y (tpath_isPath hT p q)).reverse
    set W' : T.Walk q (y • p) := Wy.copy hq rfl
    have hW'_path : W'.IsPath := walk_isPath_copy hWy_path hq rfl
    have hW'_len : W'.length = d := by
      change (Wy.copy hq rfl).length = d
      rw [walk_length_copy, SimpleGraph.Walk.length_reverse,
        SimpleGraph.Walk.length_map, hWlen]
    have hW'_first : W'.getVert 1 = y • u := by
      have h1 : W'.getVert 1 = Wy.getVert 1 := SimpleGraph.Walk.getVert_copy _ _ _ _
      rw [h1]
      have h2 : Wy.getVert 1 = (W.map (smulHom hact y)).getVert (W.length - 1) := by
        rw [SimpleGraph.Walk.getVert_reverse]
        simp [SimpleGraph.Walk.length_map]
      rw [h2, SimpleGraph.Walk.getVert_map]
      simp [u, hWlen, smulHom]
    have hcat_path : (W.append W').IsPath := by
      apply isPath_of_no_backtrack hT (W.append W')
      intro i hi
      have hlen_cat : (W.append W').length = d + d := by
        rw [SimpleGraph.Walk.length_append, hWlen, hW'_len]
      by_cases h1 : i + 2 ≤ d
      · rw [walk_getVert_append_left _ _ (by omega),
            walk_getVert_append_left _ _ (by omega)]
        intro heq
        have := tdist_getVert_path hT (tpath_isPath hT p q) (i := i) (j := i + 2)
          (by omega) (by change i + 2 ≤ W.length; omega)
        rw [heq, tdist_self] at this
        omega
      · by_cases h2 : d ≤ i
        · rw [walk_getVert_append_right _ _ (by omega),
              walk_getVert_append_right _ _ (by omega), hWlen]
          intro heq
          have := tdist_getVert_path hT hW'_path (i := i - d) (j := i + 2 - d)
            (by omega) (by omega)
          rw [heq, tdist_self] at this
          omega
        · have hid : i = d - 1 := by omega
          subst hid
          rw [walk_getVert_append_left _ _ (by omega)]
          rw [walk_getVert_append_right _ _ (by omega), hWlen]
          have hsub : d - 1 + 2 - d = 1 := by omega
          rw [hsub, hW'_first]
          exact hyu.symm
    have hq_mem : q ∈ (tpath hT p (y • p)).support := by
      rw [← tpath_eq hT hcat_path, SimpleGraph.Walk.support_append]
      exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support W)
    have hqx : x • q = q := isConvex_fix hT hact x p hp (y • p) hyp q hq_mem
    have hmin : d ≤ 0 := Nat.find_min' hP ⟨q, q, hqx, hq, tdist_self hT q⟩
    omega

private lemma serre_elliptic_product {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    (hT : T.IsTree) (hact : ∀ (g : G) (u v : V), T.Adj u v → T.Adj (g • u) (g • v))
    {x y : G}
    (hx : ∃ p : V, x • p = p) (hy : ∃ q : V, y • q = q) (hxy : ∃ z : V, (x * y) • z = z) :
    ∃ v : V, x • v = v ∧ y • v = v := by
  classical
  let P : ℕ → Prop := fun d => ∃ p q : V, x • p = p ∧ y • q = q ∧ tdist hT p q = d
  have hP : ∃ d, P d := by
    obtain ⟨p, hp⟩ := hx; obtain ⟨q, hq⟩ := hy
    exact ⟨tdist hT p q, p, q, hp, hq, rfl⟩
  set d := Nat.find hP
  obtain ⟨p, q, hp, hq, hd⟩ := Nat.find_spec hP
  by_cases hd0 : d = 0
  · have hpq : p = q := (tdist_eq_zero_iff hT p q).mp (hd.trans hd0)
    subst hpq
    exact ⟨p, hp, hq⟩
  · exfalso
    obtain ⟨z, hz⟩ := hxy
    have hyz_eq : y • z = x⁻¹ • z := by
      symm; rw [inv_smul_eq_iff, ← mul_smul]; exact hz.symm
    set W := tpath hT p q
    have hWlen : W.length = d := hd
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    obtain ⟨m, hm_zp, hm_W, hfirst⟩ :=
      exists_first_mem_support (S := {v | v ∈ W.support}) (tpath hT z p)
        (SimpleGraph.Walk.start_mem_support W)
    obtain ⟨i, rfl, hi_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hm_W
    set Q := (tpath hT z p).takeUntil (W.getVert i) hm_zp
    have hQ_path : Q.IsPath := (tpath_isPath hT z p).takeUntil hm_zp
    have hzp_dist : tdist hT z p = Q.length + i := by
      have hspec := (tpath hT z p).take_spec hm_zp
      have hlen := congrArg SimpleGraph.Walk.length hspec
      rw [SimpleGraph.Walk.length_append] at hlen
      have hdrop : ((tpath hT z p).dropUntil (W.getVert i) hm_zp).IsPath :=
        (tpath_isPath hT z p).dropUntil hm_zp
      have hdl : ((tpath hT z p).dropUntil (W.getVert i) hm_zp).length = i := by
        have h1 : ((tpath hT z p).dropUntil (W.getVert i) hm_zp).length =
            tdist hT (W.getVert i) p := by
          unfold tdist; rw [tpath_eq hT hdrop]
        rw [h1, tdist_comm]
        have := tdist_getVert_path hT (tpath_isPath hT p q) (i := 0) (j := i)
          (Nat.zero_le _) hi_le
        simpa [W.getVert_zero] using this
      change Q.length + ((tpath hT z p).dropUntil (W.getVert i) hm_zp).length =
        (tpath hT z p).length at hlen
      unfold tdist; omega
    have hzq_dist : tdist hT z q = Q.length + (d - i) := by
      have hdropW : (W.dropUntil (W.getVert i) hm_W).IsPath :=
        (tpath_isPath hT p q).dropUntil hm_W
      have hcat : (Q.append (W.dropUntil (W.getVert i) hm_W)).IsPath := by
        apply isPath_append_of_inter_eq hQ_path hdropW
        intro v hv1 hv2
        exact hfirst v hv1 (SimpleGraph.Walk.support_dropUntil_subset_support W hm_W hv2)
      have hlen : tdist hT z q = Q.length + (W.dropUntil (W.getVert i) hm_W).length := by
        unfold tdist
        rw [← tpath_eq hT hcat, SimpleGraph.Walk.length_append]
      have hdl : (W.dropUntil (W.getVert i) hm_W).length = d - i := by
        have h1 : (W.dropUntil (W.getVert i) hm_W).length = tdist hT (W.getVert i) q := by
          unfold tdist; rw [tpath_eq hT hdropW]
        rw [h1]
        have h2 := tdist_getVert_path hT (tpath_isPath hT p q) (i := i) (j := W.length)
          hi_le le_rfl
        change tdist hT (W.getVert i) (W.getVert W.length) = W.length - i at h2
        rw [W.getVert_length, hWlen] at h2
        exact h2
      omega
    have hdist_xp : tdist hT (x⁻¹ • z) p = tdist hT z p := by
      have := tdist_smul hT hact x (x⁻¹ • z) p
      simpa [hp] using this.symm
    have hdist_yq : tdist hT (y • z) q = tdist hT z q := by
      have := tdist_smul hT hact y z q
      simpa [hq] using this
    by_cases hi0 : i = 0
    · set u := W.getVert (d - 1)
      have hyu : y • u ≠ u := by
        intro heq
        have hdu : tdist hT p u = d - 1 := by
          have h2 := tdist_getVert_path hT (tpath_isPath hT p q) (i := 0) (j := d - 1)
            (Nat.zero_le _) (by change d - 1 ≤ W.length; omega)
          simpa [W.getVert_zero] using h2
        have := Nat.find_min' hP ⟨p, u, hp, heq, hdu⟩
        omega
      set R := tpath hT (y • z) q
      have hR_eq : R = ((tpath hT z q).map (smulHom hact y)).copy rfl hq := by
        apply (tpath_eq hT _).symm
        exact walk_isPath_copy (map_smul_isPath hact y (tpath_isPath hT z q)) rfl hq
      have hzq_eq : tpath hT z q = Q.append (W.dropUntil (W.getVert i) hm_W) := by
        apply (tpath_eq hT _).symm
        apply isPath_append_of_inter_eq hQ_path ((tpath_isPath hT p q).dropUntil hm_W)
        intro v hv1 hv2
        exact hfirst v hv1 (SimpleGraph.Walk.support_dropUntil_subset_support W hm_W hv2)
      have hRlen : R.length = Q.length + d := by
        have h1 : R.length = tdist hT (y • z) q := rfl
        rw [h1, hdist_yq, hzq_dist]; omega
      have hR_penult : R.getVert (R.length - 1) = y • u := by
        have hlen_zq : (tpath hT z q).length = R.length := by
          change tdist hT z q = tdist hT (y • z) q; exact hdist_yq.symm
        have h1 : R.getVert (R.length - 1) =
            y • (tpath hT z q).getVert ((tpath hT z q).length - 1) := by
          rw [← hlen_zq, hR_eq, walk_getVert_copy, SimpleGraph.Walk.getVert_map]
          rfl
        rw [h1]
        have hdrop_eq : (W.dropUntil (W.getVert i) hm_W).length = d := by
          have h2 := tdist_getVert_path hT (tpath_isPath hT p q) (i := 0) (j := W.length)
            (Nat.zero_le _) le_rfl
          change tdist hT (W.getVert 0) (W.getVert W.length) = W.length - 0 at h2
          rw [W.getVert_length, hWlen, Nat.sub_zero] at h2
          have h1' : (W.dropUntil (W.getVert i) hm_W).length = tdist hT (W.getVert i) q := by
            unfold tdist; rw [tpath_eq hT ((tpath_isPath hT p q).dropUntil hm_W)]
          rw [h1', hi0]; exact h2
        have hdrop_W : W.dropUntil (W.getVert i) hm_W =
            W.copy (by simp [hi0, W.getVert_zero]) rfl := by
          apply (tpath_eq hT ((tpath_isPath hT p q).dropUntil hm_W)).trans
          apply (tpath_eq hT _).symm
          exact walk_isPath_copy (tpath_isPath hT p q) _ rfl
        have hzq_gv : (tpath hT z q).getVert ((tpath hT z q).length - 1) = u := by
          rw [hzq_eq, SimpleGraph.Walk.length_append, hdrop_eq]
          rw [walk_getVert_append_right _ _ (by omega)]
          have hsub : Q.length + d - 1 - Q.length = d - 1 := by omega
          rw [hsub, hdrop_W, walk_getVert_copy]
        rw [hzq_gv]
      have hcat_path : (R.append W.reverse).IsPath := by
        apply isPath_of_no_backtrack hT (R.append W.reverse)
        intro k hk
        by_cases h1 : k + 2 ≤ R.length
        · rw [walk_getVert_append_left _ _ (by omega),
              walk_getVert_append_left _ _ (by omega)]
          intro heq
          have := tdist_getVert_path hT (tpath_isPath hT (y • z) q) (i := k) (j := k + 2)
            (by omega) h1
          rw [heq, tdist_self] at this; omega
        · by_cases h2 : R.length ≤ k
          · rw [walk_getVert_append_right _ _ (by omega),
                walk_getVert_append_right _ _ (by omega)]
            intro heq
            have hWrev_len : W.reverse.length = d := by
              rw [SimpleGraph.Walk.length_reverse, hWlen]
            have htot : (R.append W.reverse).length = R.length + d := by
              rw [SimpleGraph.Walk.length_append, hWrev_len]
            have := tdist_getVert_path hT (tpath_isPath hT p q).reverse
              (i := k - R.length) (j := k + 2 - R.length) (by omega)
              (by change k + 2 - R.length ≤ W.reverse.length; omega)
            rw [heq, tdist_self] at this; omega
          · have hkR : k = R.length - 1 := by omega
            subst hkR
            rw [walk_getVert_append_left _ _ (by omega)]
            rw [walk_getVert_append_right _ _ (by omega)]
            have hsub : R.length - 1 + 2 - R.length = 1 := by omega
            rw [hsub, hR_penult, SimpleGraph.Walk.getVert_reverse]
            simp only [hWlen]
            exact hyu
      have hdist_yp : tdist hT (y • z) p = R.length + d := by
        unfold tdist
        rw [← tpath_eq hT hcat_path, SimpleGraph.Walk.length_append,
          SimpleGraph.Walk.length_reverse, hWlen]
      have hdist_yp' : tdist hT (x⁻¹ • z) p = R.length + d := by
        rw [← hyz_eq]; exact hdist_yp
      rw [hdist_xp, hzp_dist] at hdist_yp'
      omega
    · set v₁ := W.getVert 1
      have hxv₁ : x⁻¹ • v₁ ≠ v₁ := by
        intro heq
        have hxv₁' : x • v₁ = v₁ := by rw [inv_smul_eq_iff] at heq; exact heq.symm
        have hdv₁ : tdist hT v₁ q = d - 1 := by
          have h2 := tdist_getVert_path hT (tpath_isPath hT p q) (i := 1) (j := W.length)
            (by omega) le_rfl
          change tdist hT (W.getVert 1) (W.getVert W.length) = W.length - 1 at h2
          rw [W.getVert_length, hWlen] at h2
          exact h2
        have := Nat.find_min' hP ⟨v₁, q, hxv₁', hq, hdv₁⟩
        omega
      set R := tpath hT (x⁻¹ • z) p
      have hRlen : R.length = Q.length + i := by
        have h1 : R.length = tdist hT (x⁻¹ • z) p := rfl
        rw [h1, hdist_xp, hzp_dist]
      have hxp : x⁻¹ • p = p := by rw [inv_smul_eq_iff]; exact hp.symm
      have hR_eq : R = ((tpath hT z p).map (smulHom hact x⁻¹)).copy rfl hxp := by
        apply (tpath_eq hT _).symm
        exact walk_isPath_copy (map_smul_isPath hact x⁻¹ (tpath_isPath hT z p)) rfl hxp
      have hR_penult : R.getVert (R.length - 1) = x⁻¹ • v₁ := by
        have hlen_zp : (tpath hT z p).length = R.length := by
          change tdist hT z p = tdist hT (x⁻¹ • z) p; exact hdist_xp.symm
        have h1 : R.getVert (R.length - 1) =
            x⁻¹ • (tpath hT z p).getVert ((tpath hT z p).length - 1) := by
          rw [← hlen_zp, hR_eq, walk_getVert_copy, SimpleGraph.Walk.getVert_map]
          rfl
        rw [h1]
        have hspec := (tpath hT z p).take_spec hm_zp
        have hdrop_eq : (tpath hT z p).dropUntil (W.getVert i) hm_zp =
            (W.takeUntil (W.getVert i) hm_W).reverse := by
          apply (tpath_eq hT ((tpath_isPath hT z p).dropUntil hm_zp)).trans
          exact (tpath_eq hT ((tpath_isPath hT p q).takeUntil hm_W).reverse).symm
        have htake_len : (W.takeUntil (W.getVert i) hm_W).length = i := by
          have h1' : (W.takeUntil (W.getVert i) hm_W).length = tdist hT p (W.getVert i) := by
            unfold tdist; rw [tpath_eq hT ((tpath_isPath hT p q).takeUntil hm_W)]
          rw [h1']
          have := tdist_getVert_path hT (tpath_isPath hT p q) (i := 0) (j := i)
            (Nat.zero_le _) hi_le
          simpa [W.getVert_zero] using this
        have hzp_gv : (tpath hT z p).getVert ((tpath hT z p).length - 1) = v₁ := by
          conv_lhs => rw [← hspec]
          rw [SimpleGraph.Walk.length_append, hdrop_eq, SimpleGraph.Walk.length_reverse, htake_len]
          rw [walk_getVert_append_right _ _ (by omega)]
          have hsub : Q.length + i - 1 - Q.length = i - 1 := by omega
          rw [hsub, SimpleGraph.Walk.getVert_reverse, htake_len]
          have hsub2 : i - (i - 1) = 1 := by omega
          rw [hsub2]
          have hWs : (W.takeUntil (W.getVert i) hm_W).append (W.dropUntil (W.getVert i) hm_W) = W :=
            W.take_spec hm_W
          have hv1_eq : (W.takeUntil (W.getVert i) hm_W).getVert 1 = W.getVert 1 := by
            conv_rhs => rw [← hWs]
            exact (walk_getVert_append_left _ _ (by omega)).symm
          exact hv1_eq
        rw [hzp_gv]
      have hcat_path : (R.append W).IsPath := by
        apply isPath_of_no_backtrack hT (R.append W)
        intro k hk
        by_cases h1 : k + 2 ≤ R.length
        · rw [walk_getVert_append_left _ _ (by omega),
              walk_getVert_append_left _ _ (by omega)]
          intro heq
          have := tdist_getVert_path hT (tpath_isPath hT (x⁻¹ • z) p) (i := k) (j := k + 2)
            (by omega) h1
          rw [heq, tdist_self] at this; omega
        · by_cases h2 : R.length ≤ k
          · rw [walk_getVert_append_right _ _ (by omega),
                walk_getVert_append_right _ _ (by omega)]
            intro heq
            have htot : (R.append W).length = R.length + d := by
              rw [SimpleGraph.Walk.length_append, hWlen]
            have := tdist_getVert_path hT (tpath_isPath hT p q)
              (i := k - R.length) (j := k + 2 - R.length) (by omega)
              (by change k + 2 - R.length ≤ W.length; omega)
            rw [heq, tdist_self] at this; omega
          · have hkR : k = R.length - 1 := by omega
            subst hkR
            rw [walk_getVert_append_left _ _ (by omega)]
            rw [walk_getVert_append_right _ _ (by omega)]
            have hsub : R.length - 1 + 2 - R.length = 1 := by omega
            rw [hsub, hR_penult]
            exact hxv₁
      have hdist_xq : tdist hT (x⁻¹ • z) q = R.length + d := by
        unfold tdist
        rw [← tpath_eq hT hcat_path, SimpleGraph.Walk.length_append, hWlen]
      have hdist_xq' : tdist hT (y • z) q = R.length + d := by
        rw [hyz_eq]; exact hdist_xq
      rw [hdist_yq, hzq_dist] at hdist_xq'
      omega

/-! ### Section 6: Axis & Centralizer Theorem (for actions without edge inversions) -/

private lemma int_isometry_affine (σ : ℤ → ℤ)
    (hiso : ∀ a b : ℤ, (σ a - σ b).natAbs = (a - b).natAbs) :
    ∃ ε c : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ n : ℤ, σ n = ε * n + c := by
  have h1 : (σ 1 - σ 0).natAbs = 1 := by simpa using hiso 1 0
  set ε := σ 1 - σ 0
  set c := σ 0
  have hε : ε = 1 ∨ ε = -1 := by omega
  refine ⟨ε, c, hε, ?_⟩
  intro n
  have hn0 := hiso n 0
  have hn1 := hiso n 1
  rcases hε with h | h
  · rw [h]; omega
  · rw [h]; omega

private lemma affine_comm_translation {σ₁ σ₂ σ₁' σ₂' : ℤ → ℤ}
    (h1 : ∃ ε c : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ n, σ₁ n = ε * n + c)
    (h2 : ∃ ε c : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ n, σ₂ n = ε * n + c)
    (hi1 : ∀ n, σ₁ (σ₁' n) = n) (hi2 : ∀ n, σ₂ (σ₂' n) = n) :
    ∃ t : ℤ, ∀ n : ℤ, σ₁ (σ₂ (σ₁' (σ₂' n))) = n + t := by
  obtain ⟨e1, c1, he1, hs1⟩ := h1
  obtain ⟨e2, c2, he2, hs2⟩ := h2
  have hs1' : ∀ n, σ₁' n = e1 * (n - c1) := by
    intro n
    have h := hi1 n
    rw [hs1] at h
    rcases he1 with rfl | rfl <;> omega
  have hs2' : ∀ n, σ₂' n = e2 * (n - c2) := by
    intro n
    have h := hi2 n
    rw [hs2] at h
    rcases he2 with rfl | rfl <;> omega
  refine ⟨(1 - e2) * c1 + (e1 - 1) * c2, fun n => ?_⟩
  rw [hs2', hs1', hs2, hs1]
  rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;> ring

private lemma affine_sq_translation {σ : ℤ → ℤ}
    (h : ∃ ε c : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ n, σ n = ε * n + c) :
    ∃ t : ℤ, ∀ n : ℤ, σ (σ n) = n + t := by
  obtain ⟨e, c, he, hs⟩ := h
  refine ⟨e * c + c, fun n => ?_⟩
  rw [hs, hs]
  rcases he with rfl | rfl <;> ring

private def axisWalk {V : Type*} {T : SimpleGraph V} (φ : ℤ → V)
    (hadj : ∀ k : ℤ, T.Adj (φ k) (φ (k + 1))) (a : ℤ) :
    ∀ k : ℕ, T.Walk (φ a) (φ (a + k))
  | 0 => SimpleGraph.Walk.nil.copy rfl (by simp)
  | k + 1 =>
    ((axisWalk φ hadj a k).concat (hadj (a + k))).copy rfl (by push_cast; ring_nf)

private lemma axisWalk_length {V : Type*} {T : SimpleGraph V} (φ : ℤ → V)
    (hadj : ∀ k : ℤ, T.Adj (φ k) (φ (k + 1))) (a : ℤ) (k : ℕ) :
    (axisWalk φ hadj a k).length = k := by
  induction k with
  | zero => simp [axisWalk]
  | succ k ih =>
    simp [axisWalk, SimpleGraph.Walk.length_concat, ih]

private lemma axisWalk_getVert {V : Type*} {T : SimpleGraph V} (φ : ℤ → V)
    (hadj : ∀ k : ℤ, T.Adj (φ k) (φ (k + 1))) (a : ℤ) (k : ℕ) :
    ∀ i ≤ k, (axisWalk φ hadj a k).getVert i = φ (a + i) := by
  induction k with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    subst this; simp [axisWalk]
  | succ k ih =>
    intro i hi
    simp only [axisWalk, SimpleGraph.Walk.getVert_copy]
    by_cases hle : i ≤ k
    · rw [walk_getVert_concat_le _ _ (by rw [axisWalk_length]; exact hle)]
      exact ih i hle
    · have hik : i = k + 1 := by omega
      subst hik
      have hlen : ((axisWalk φ hadj a k).concat (hadj (a + k))).length = k + 1 := by
        rw [SimpleGraph.Walk.length_concat, axisWalk_length]
      have hgv := SimpleGraph.Walk.getVert_length ((axisWalk φ hadj a k).concat (hadj (a + k)))
      rw [hlen] at hgv
      rw [hgv]
      congr 1; push_cast; ring

private lemma axis_isometry {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (φ : ℤ → V)
    (hadj : ∀ k : ℤ, T.Adj (φ k) (φ (k + 1)))
    (hnb : ∀ k : ℤ, φ k ≠ φ (k + 2)) (a b : ℤ) :
    tdist hT (φ a) (φ b) = (a - b).natAbs := by
  suffices hle : ∀ a b : ℤ, a ≤ b → tdist hT (φ a) (φ b) = (b - a).toNat by
    rcases le_total a b with h | h
    · rw [hle a b h]; omega
    · rw [tdist_comm, hle b a h]; omega
  intro a b hab
  set k := (b - a).toNat
  have hbk : a + (k : ℤ) = b := by omega
  have hpath : (axisWalk φ hadj a k).IsPath := by
    apply isPath_of_no_backtrack hT (axisWalk φ hadj a k)
    intro i hi
    rw [axisWalk_length] at hi
    rw [axisWalk_getVert φ hadj a k i (by omega),
        axisWalk_getVert φ hadj a k (i + 2) hi]
    have h := hnb (a + i)
    convert h using 2
    push_cast; ring
  have : tdist hT (φ a) (φ (a + k)) = k := by
    unfold tdist; rw [← tpath_eq hT hpath, axisWalk_length]
  simpa [hbk] using this

private lemma int_ediv_add_step (k : ℤ) {L : ℕ} (hL : 0 < L) {s : ℤ}
    (hs0 : 0 ≤ k % (L : ℤ) + s) (hsL : k % (L : ℤ) + s < (L : ℤ)) :
    (k + s) / (L : ℤ) = k / (L : ℤ) ∧ (k + s) % (L : ℤ) = k % (L : ℤ) + s := by
  have hdecomp : k + s = (k % (L : ℤ) + s) + (L : ℤ) * (k / (L : ℤ)) := by
    have := Int.mul_ediv_add_emod k (L : ℤ)
    linarith
  have hLne : (L : ℤ) ≠ 0 := by omega
  constructor
  · rw [hdecomp, Int.add_mul_ediv_left _ _ hLne,
      Int.ediv_eq_zero_of_lt hs0 hsL, zero_add]
  · rw [hdecomp, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hs0 hsL]

private lemma int_ediv_add_wrap (k : ℤ) {L : ℕ} (hL : 0 < L) {s : ℤ}
    (hs0 : (L : ℤ) ≤ k % (L : ℤ) + s) (hsL : k % (L : ℤ) + s < 2 * (L : ℤ)) :
    (k + s) / (L : ℤ) = k / (L : ℤ) + 1 ∧ (k + s) % (L : ℤ) = k % (L : ℤ) + s - (L : ℤ) := by
  have hdecomp : k + s = (k % (L : ℤ) + s - (L : ℤ)) + (L : ℤ) * (k / (L : ℤ) + 1) := by
    have := Int.mul_ediv_add_emod k (L : ℤ)
    linarith
  have hLne : (L : ℤ) ≠ 0 := by omega
  constructor
  · rw [hdecomp, Int.add_mul_ediv_left _ _ hLne,
      Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
  · rw [hdecomp, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

private lemma hyperbolic_centralizer_edge {G V : Type*} [Group G] {T : SimpleGraph V}
    [MulAction G V]
    (hT : T.IsTree) (hact : ∀ (g : G) (u v : V), T.Adj u v → T.Adj (g • u) (g • v))
    (hnoinv : ∀ (g : G) (u v : V), T.Adj u v → ¬ (g • u = v ∧ g • v = u))
    {g : G} (hnofix : ¬ ∃ v : V, g • v = v) :
    ∃ u₀ v₀ : V, T.Adj u₀ v₀ ∧
      (∀ a b c d : G, a * g = g * a → b * g = g * b → c * g = g * c → d * g = g * d →
        comm (comm a b) (comm c d) ∈ MulAction.stabilizer G u₀ ⊓ MulAction.stabilizer G v₀) ∧
      (∀ x y z : G, x * g = g * x → y * g = g * y → z * g = g * z → Z3Indep x y z →
        ∃ p q : G, p ∈ MulAction.stabilizer G u₀ ⊓ MulAction.stabilizer G v₀ ∧
          q ∈ MulAction.stabilizer G u₀ ⊓ MulAction.stabilizer G v₀ ∧ Z2Indep p q) := by
  classical
  have hne : Nonempty V := hT.connected.nonempty
  let P : ℕ → Prop := fun L => ∃ v : V, tdist hT v (g • v) = L
  have hP : ∃ L, P L := ⟨tdist hT hne.some (g • hne.some), hne.some, rfl⟩
  set L := Nat.find hP
  obtain ⟨v₀, hv₀⟩ := Nat.find_spec hP
  have hL_pos : 0 < L := by
    by_contra h0
    have hL0 : L = 0 := by omega
    have := (tdist_eq_zero_iff hT v₀ (g • v₀)).mp (hv₀.trans hL0)
    exact hnofix ⟨v₀, this.symm⟩
  set W := tpath hT v₀ (g • v₀)
  have hWlen : W.length = L := hv₀
  have hnb_seam : g • W.getVert 1 ≠ W.getVert (L - 1) := by
    intro heq
    by_cases hL1 : L = 1
    · have hv1 : W.getVert 1 = g • v₀ := by rw [← hL1, ← hWlen, W.getVert_length]
      have hv0' : W.getVert (L - 1) = v₀ := by simp [hL1, W.getVert_zero]
      rw [hv1, hv0'] at heq
      have hadj : T.Adj v₀ (g • v₀) := by
        have := W.adj_getVert_succ (i := 0) (by omega)
        simpa [W.getVert_zero, hv1] using this
      exact hnoinv g v₀ (g • v₀) hadj ⟨rfl, heq⟩
    · have hL2 : 2 ≤ L := by omega
      have hd1 : tdist hT (W.getVert 1) (g • W.getVert 1) = L - 2 := by
        rw [heq]
        have := tdist_getVert_path hT (tpath_isPath hT v₀ (g • v₀))
          (i := 1) (j := L - 1) (by omega) (by change L - 1 ≤ W.length; omega)
        omega
      have hmin := Nat.find_min' hP ⟨W.getVert 1, hd1⟩
      omega
  let φ : ℤ → V := fun k => (g ^ (k / (L : ℤ))) • W.getVert (k % (L : ℤ)).toNat
  have hφ_shift : ∀ k : ℤ, φ (k + L) = g • φ k := by
    intro k
    have hmod_nn : 0 ≤ k % (L : ℤ) := Int.emod_nonneg k (by omega)
    have hmod_lt : k % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos k (by omega)
    obtain ⟨hdiv, hmod⟩ := int_ediv_add_wrap k hL_pos (s := (L : ℤ)) (by omega) (by omega)
    have hmod' : (k + (L : ℤ)) % (L : ℤ) = k % (L : ℤ) := by omega
    simp only [φ, hdiv, hmod', add_comm (k / (L : ℤ)) 1, zpow_one_add, mul_smul]
  have hφ_adj : ∀ k : ℤ, T.Adj (φ k) (φ (k + 1)) := by
    intro k
    have hmod_nn : 0 ≤ k % (L : ℤ) := Int.emod_nonneg k (by omega)
    have hmod_lt : k % (L : ℤ) < L := Int.emod_lt_of_pos k (by omega)
    set r := (k % (L : ℤ)).toNat
    have hr_lt : r < L := by omega
    by_cases hr_last : r + 1 < L
    · obtain ⟨hdiv, hmod⟩ := int_ediv_add_step k hL_pos (s := 1) (by omega) (by omega)
      simp only [φ, hdiv, hmod]
      have htoNat : (k % (L : ℤ) + 1).toNat = r + 1 := by omega
      rw [htoNat]
      exact hact _ _ _ (W.adj_getVert_succ (by omega))
    · obtain ⟨hdiv, hmod⟩ := int_ediv_add_wrap k hL_pos (s := 1) (by omega) (by omega)
      have hmod0 : (k + 1) % (L : ℤ) = 0 := by omega
      simp only [φ, hdiv, hmod0, Int.toNat_zero, W.getVert_zero, zpow_add_one, mul_smul]
      have hadj0 : T.Adj (W.getVert r) (g • v₀) := by
        have := W.adj_getVert_succ (i := r) (by omega)
        have hr1 : r + 1 = W.length := by omega
        rw [hr1, W.getVert_length] at this
        exact this
      exact hact _ _ _ hadj0
  have hφ_nb : ∀ k : ℤ, φ k ≠ φ (k + 2) := by
    intro k
    have hmod_nn : 0 ≤ k % (L : ℤ) := Int.emod_nonneg k (by omega)
    have hmod_lt : k % (L : ℤ) < L := Int.emod_lt_of_pos k (by omega)
    set r := (k % (L : ℤ)).toNat
    by_cases h2 : r + 2 < L
    · obtain ⟨hdiv, hmod⟩ := int_ediv_add_step k hL_pos (s := 2) (by omega) (by omega)
      simp only [φ, hdiv, hmod]
      intro heq
      have heq' := MulAction.injective (g ^ (k / (L : ℤ))) heq
      have htoNat : (k % (L : ℤ) + 2).toNat = r + 2 := by omega
      rw [htoNat] at heq'
      have := tdist_getVert_path hT (tpath_isPath hT v₀ (g • v₀)) (i := r) (j := r + 2)
        (by omega) (by change r + 2 ≤ W.length; omega)
      rw [heq', tdist_self] at this; omega
    · by_cases hr_last : r + 1 < L
      · obtain ⟨hdiv, hmod⟩ := int_ediv_add_wrap k hL_pos (s := 2) (by omega) (by omega)
        have hmod0 : (k + 2) % (L : ℤ) = 0 := by omega
        simp only [φ, hdiv, hmod0, Int.toNat_zero, W.getVert_zero, zpow_add_one, mul_smul]
        intro heq
        have heq' := MulAction.injective (g ^ (k / (L : ℤ))) heq
        have hEnd : W.getVert L = g • v₀ := by rw [← hWlen, W.getVert_length]
        have h2 := tdist_getVert_path hT (tpath_isPath hT v₀ (g • v₀)) (i := r) (j := L)
          (by omega) (by change L ≤ W.length; omega)
        change tdist hT (W.getVert r) (W.getVert L) = L - r at h2
        have h3 : W.getVert r = W.getVert L := heq'.trans hEnd.symm
        rw [h3, tdist_self] at h2; omega
      · by_cases hL1 : L = 1
        · have hk0 : φ k = g ^ k • v₀ := by simp [φ, hL1, W.getVert_zero]
          have hk2 : φ (k + 2) = g ^ (k + 2) • v₀ := by simp [φ, hL1, W.getVert_zero]
          rw [hk0, hk2]
          intro heq
          have heq' : v₀ = (g * g) • v₀ := by
            have h1 : g ^ k • v₀ = g ^ k • ((g * g) • v₀) := by
              rw [← mul_smul, ← zpow_two, ← zpow_add]; exact heq
            exact MulAction.injective (g ^ k) h1
          have hv1 : W.getVert 1 = g • v₀ := by rw [← hL1, ← hWlen, W.getVert_length]
          have hv0' : W.getVert (L - 1) = v₀ := by simp [hL1, W.getVert_zero]
          apply hnb_seam
          rw [hv1, hv0', ← mul_smul]; exact heq'.symm
        · have hr_eq : r = L - 1 := by omega
          obtain ⟨hdiv, hmod⟩ := int_ediv_add_wrap k hL_pos (s := 2) (by omega) (by omega)
          have hmod1 : (k + 2) % (L : ℤ) = 1 := by omega
          simp only [φ, hdiv, hmod1, zpow_add_one, mul_smul]
          intro heq
          have heq' := MulAction.injective (g ^ (k / (L : ℤ))) heq
          have h1 : g • W.getVert 1 = W.getVert r := by
            simpa only [Int.toNat_one] using heq'.symm
          exact hnb_seam (hr_eq ▸ h1)
  have hφ_iso : ∀ a b : ℤ, tdist hT (φ a) (φ b) = (a - b).natAbs :=
    axis_isometry hT φ hφ_adj hφ_nb
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    have := hφ_iso a b
    rw [hab, tdist_self] at this
    omega
  have haxis_mem : ∀ w : V, tdist hT w (g • w) = L → ∃ k : ℤ, φ k = w := by
    intro w hw
    obtain ⟨m, hm_q, hm_rng, hfirst⟩ :=
      exists_first_mem_support (S := Set.range φ) (tpath hT w (φ 0)) ⟨0, rfl⟩
    obtain ⟨k, rfl⟩ := hm_rng
    set Q := (tpath hT w (φ 0)).takeUntil (φ k) hm_q
    have hQ_path : Q.IsPath := (tpath_isPath hT w (φ 0)).takeUntil hm_q
    by_cases hQ0 : Q.length = 0
    · exact ⟨k, (SimpleGraph.Walk.eq_of_length_eq_zero hQ0).symm⟩
    · exfalso
      have hQ_pos : 0 < Q.length := Nat.pos_of_ne_zero hQ0
      set A := axisWalk φ hφ_adj k L
      have hA_len : A.length = L := axisWalk_length φ hφ_adj k L
      have hA_path : A.IsPath := by
        apply isPath_of_no_backtrack hT A
        intro i hi
        rw [hA_len] at hi
        rw [axisWalk_getVert φ hφ_adj k L i (by omega),
            axisWalk_getVert φ hφ_adj k L (i + 2) hi]
        have := hφ_nb (k + i)
        convert this using 2; push_cast; ring
      set Q2 : T.Walk (φ (k + L)) (g • w) :=
        ((Q.map (smulHom hact g)).reverse).copy (hφ_shift k).symm rfl
      have hQ2_path : Q2.IsPath :=
        walk_isPath_copy (map_smul_isPath hact g hQ_path).reverse (hφ_shift k).symm rfl
      have hQ2_len : Q2.length = Q.length := by
        change (((Q.map (smulHom hact g)).reverse).copy (hφ_shift k).symm rfl).length = Q.length
        rw [walk_length_copy, SimpleGraph.Walk.length_reverse,
          SimpleGraph.Walk.length_map]
      have hQ_penult_not_rng : Q.getVert (Q.length - 1) ∉ Set.range φ := by
        intro hrng
        have hmem := SimpleGraph.Walk.getVert_mem_support Q (Q.length - 1)
        have heq := hfirst _ hmem hrng
        have := tdist_getVert_path hT hQ_path (i := Q.length - 1) (j := Q.length)
          (by omega) le_rfl
        rw [Q.getVert_length, heq, tdist_self] at this
        omega
      have hQ2_first_not_rng : Q2.getVert 1 ∉ Set.range φ := by
        have hgv : Q2.getVert 1 = g • Q.getVert (Q.length - 1) := by
          change (((Q.map (smulHom hact g)).reverse).copy (hφ_shift k).symm rfl).getVert 1 = _
          rw [walk_getVert_copy, SimpleGraph.Walk.getVert_reverse,
            SimpleGraph.Walk.length_map, SimpleGraph.Walk.getVert_map]
          rfl
        rw [hgv]
        rintro ⟨t, ht⟩
        apply hQ_penult_not_rng
        refine ⟨t - L, ?_⟩
        apply MulAction.injective g
        change g • φ (t - L) = g • Q.getVert (Q.length - 1)
        rw [← hφ_shift (t - L), show t - (L : ℤ) + (L : ℤ) = t by ring, ht]
      have hfull_path : ((Q.append A).append Q2).IsPath := by
        apply isPath_of_no_backtrack hT ((Q.append A).append Q2)
        intro i hi
        have hQA_len : (Q.append A).length = Q.length + L := by
          rw [SimpleGraph.Walk.length_append, hA_len]
        by_cases h1 : i + 2 ≤ Q.length
        · rw [walk_getVert_append_left (Q.append A) Q2 (by omega),
              walk_getVert_append_left (Q.append A) Q2 (by omega),
              walk_getVert_append_left Q A (by omega),
              walk_getVert_append_left Q A h1]
          intro heq
          have := tdist_getVert_path hT hQ_path (i := i) (j := i + 2) (by omega) h1
          rw [heq, tdist_self] at this; omega
        · by_cases h2 : i = Q.length - 1
          · subst h2
            rw [walk_getVert_append_left (Q.append A) Q2 (by omega),
                walk_getVert_append_left Q A (by omega)]
            by_cases hL1 : L = 1
            · -- `i + 2 = (Q.append A).length` -> end of `A`, which is `φ (k + 1) ∈ range φ`!
              rw [walk_getVert_append_left (Q.append A) Q2 (by omega),
                  walk_getVert_append_right Q A (by omega)]
              have hsub : Q.length - 1 + 2 - Q.length = 1 := by omega
              rw [hsub, axisWalk_getVert φ hφ_adj k L 1 (by omega)]
              intro heq; exact hQ_penult_not_rng ⟨k + 1, heq.symm⟩
            · rw [walk_getVert_append_left (Q.append A) Q2 (by omega),
                  walk_getVert_append_right Q A (by omega)]
              have hsub : Q.length - 1 + 2 - Q.length = 1 := by omega
              rw [hsub, axisWalk_getVert φ hφ_adj k L 1 (by omega)]
              intro heq; exact hQ_penult_not_rng ⟨k + 1, heq.symm⟩
          · by_cases h3 : i + 2 ≤ Q.length + L
            · rw [walk_getVert_append_left (Q.append A) Q2 (by omega),
                  walk_getVert_append_left (Q.append A) Q2 (by omega),
                  walk_getVert_append_right Q A (by omega),
                  walk_getVert_append_right Q A (by omega)]
              intro heq
              have := tdist_getVert_path hT hA_path (i := i - Q.length) (j := i + 2 - Q.length)
                (by omega) (by omega)
              rw [heq, tdist_self] at this; omega
            · by_cases h4 : i = Q.length + L - 1
              · subst h4
                rw [walk_getVert_append_left (Q.append A) Q2 (by omega),
                    walk_getVert_append_right Q A (by omega),
                    walk_getVert_append_right (Q.append A) Q2 (by omega), hQA_len]
                have hsub1 : Q.length + L - 1 - Q.length = L - 1 := by omega
                have hsub2 : Q.length + L - 1 + 2 - (Q.length + L) = 1 := by omega
                rw [hsub1, hsub2, axisWalk_getVert φ hφ_adj k L (L - 1) (by omega)]
                intro heq; exact hQ2_first_not_rng ⟨k + (L - 1 : ℕ), heq⟩
              · rw [walk_getVert_append_right (Q.append A) Q2 (by omega),
                    walk_getVert_append_right (Q.append A) Q2 (by omega), hQA_len]
                intro heq
                have htot : ((Q.append A).append Q2).length = Q.length + L + Q.length := by
                  rw [SimpleGraph.Walk.length_append, hQA_len, hQ2_len]
                have := tdist_getVert_path hT hQ2_path
                  (i := i - (Q.length + L)) (j := i + 2 - (Q.length + L)) (by omega) (by omega)
                rw [heq, tdist_self] at this; omega
      have hlen_full : tdist hT w (g • w) = Q.length + L + Q.length := by
        unfold tdist
        rw [← tpath_eq hT hfull_path, SimpleGraph.Walk.length_append,
          SimpleGraph.Walk.length_append, hA_len, hQ2_len]
      omega
  have hC_pres : ∀ h : G, h * g = g * h → ∀ k : ℤ, ∃ k' : ℤ, h • φ k = φ k' := by
    intro h hcomm k
    have hg : g • (h • φ k) = h • (g • φ k) := by
      rw [← mul_smul, ← hcomm, mul_smul]
    have h1 : tdist hT (h • φ k) (g • (h • φ k)) = L := by
      rw [hg, tdist_smul hT hact h, ← hφ_shift k, hφ_iso]
      omega
    obtain ⟨k', hk'⟩ := haxis_mem (h • φ k) h1
    exact ⟨k', hk'.symm⟩
  let σ : ∀ h : G, h * g = g * h → ℤ → ℤ := fun h hc k => (hC_pres h hc k).choose
  have hσ_spec : ∀ (h : G) (hc : h * g = g * h) (k : ℤ), φ (σ h hc k) = h • φ k :=
    fun h hc k => (hC_pres h hc k).choose_spec.symm
  have hσ_iso : ∀ (h : G) (hc : h * g = g * h) (a b : ℤ),
      (σ h hc a - σ h hc b).natAbs = (a - b).natAbs := by
    intro h hc a b
    rw [← hφ_iso, hσ_spec h hc a, hσ_spec h hc b, tdist_smul hT hact h, hφ_iso]
  have hσ_aff : ∀ (h : G) (hc : h * g = g * h),
      ∃ ε c : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ n, σ h hc n = ε * n + c :=
    fun h hc => int_isometry_affine (σ h hc) (hσ_iso h hc)
  have hσ_mul : ∀ (h₁ h₂ : G) (hc₁ : h₁ * g = g * h₁) (hc₂ : h₂ * g = g * h₂) (k : ℤ),
      σ (h₁ * h₂) (by rw [mul_assoc, hc₂, ← mul_assoc, hc₁, mul_assoc]) k =
        σ h₁ hc₁ (σ h₂ hc₂ k) := by
    intro h₁ h₂ hc₁ hc₂ k
    have hc12 : (h₁ * h₂) * g = g * (h₁ * h₂) := by
      rw [mul_assoc, hc₂, ← mul_assoc, hc₁, mul_assoc]
    apply hφ_inj
    rw [hσ_spec (h₁ * h₂) hc12 k, hσ_spec h₁ hc₁ _, hσ_spec h₂ hc₂ k, mul_smul]
  have hσ_inv : ∀ (h : G) (hc : h * g = g * h) (k : ℤ),
      σ h hc (σ h⁻¹ (comm_inv_left hc) k) = k := by
    intro h hc k
    apply hφ_inj
    rw [hσ_spec h hc _, hσ_spec h⁻¹ (comm_inv_left hc) k, smul_inv_smul]
  have hcomm_trans : ∀ (a b : G) (ha : a * g = g * a) (hb : b * g = g * b),
      ∃ t : ℤ, ∀ n : ℤ, σ (comm a b) (comm_comm_right ha hb) n = n + t := by
    intro a b ha hb
    have hai := comm_inv_left ha
    have hbi := comm_inv_left hb
    obtain ⟨t, ht⟩ := affine_comm_translation (hσ_aff a ha) (hσ_aff b hb)
      (hσ_inv a ha) (hσ_inv b hb)
    refine ⟨t, fun n => ?_⟩
    have hab_g : (a * b) * g = g * (a * b) := by
      rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
    have haba_g : (a * b * a⁻¹) * g = g * (a * b * a⁻¹) := by
      rw [mul_assoc, hai, ← mul_assoc, hab_g, mul_assoc]
    have hstep := hσ_mul (a * b * a⁻¹) b⁻¹ haba_g hbi n
    have hstep2 := hσ_mul (a * b) a⁻¹ hab_g hai (σ b⁻¹ hbi n)
    have hstep3 := hσ_mul a b ha hb (σ a⁻¹ hai (σ b⁻¹ hbi n))
    change σ (a * b * a⁻¹ * b⁻¹) (comm_comm_right ha hb) n = n + t
    rw [hstep, hstep2, hstep3, ht]
  refine ⟨φ 0, φ 1, hφ_adj 0, ?_, ?_⟩
  · intro a b c d ha hb hc hd
    obtain ⟨t1, ht1⟩ := hcomm_trans a b ha hb
    obtain ⟨t2, ht2⟩ := hcomm_trans c d hc hd
    have hcab := comm_comm_right ha hb
    have hccd := comm_comm_right hc hd
    have hfix_k : ∀ k : ℤ, comm (comm a b) (comm c d) • φ k = φ k := by
      intro k
      have h1 : ∀ n, comm a b • φ n = φ (n + t1) := fun n => by rw [← hσ_spec _ hcab n, ht1 n]
      have h2 : ∀ n, comm c d • φ n = φ (n + t2) := fun n => by rw [← hσ_spec _ hccd n, ht2 n]
      have h1i : ∀ n, (comm a b)⁻¹ • φ n = φ (n - t1) := fun n => by
        rw [inv_smul_eq_iff, h1]; congr 1; ring
      have h2i : ∀ n, (comm c d)⁻¹ • φ n = φ (n - t2) := fun n => by
        rw [inv_smul_eq_iff, h2]; congr 1; ring
      change (comm a b * comm c d * (comm a b)⁻¹ * (comm c d)⁻¹) • φ k = φ k
      simp only [mul_smul, h2i, h1i, h2, h1]
      congr 1; ring
    exact ⟨hfix_k 0, hfix_k 1⟩
  · intro x y z hx hy hz hz3
    obtain ⟨tx, htx⟩ := affine_sq_translation (hσ_aff x hx)
    obtain ⟨ty, hty⟩ := affine_sq_translation (hσ_aff y hy)
    obtain ⟨tz, htz⟩ := affine_sq_translation (hσ_aff z hz)
    have hx2 : ∀ n, (x * x) • φ n = φ (n + tx) := fun n => by
      rw [mul_smul, ← hσ_spec x hx n, ← hσ_spec x hx _, htx n]
    have hy2 : ∀ n, (y * y) • φ n = φ (n + ty) := fun n => by
      rw [mul_smul, ← hσ_spec y hy n, ← hσ_spec y hy _, hty n]
    have hz2 : ∀ n, (z * z) • φ n = φ (n + tz) := fun n => by
      rw [mul_smul, ← hσ_spec z hz n, ← hσ_spec z hz _, htz n]
    have hpow_trans : ∀ (u : G) (tu : ℤ), (∀ n, u • φ n = φ (n + tu)) →
        ∀ (m : ℤ) (n : ℤ), (u ^ m) • φ n = φ (n + m * tu) := by
      intro u tu hu m
      induction m using Int.induction_on with
      | zero => intro n; simp
      | succ k ih =>
        intro n
        rw [zpow_add_one, mul_smul, hu, ih]; congr 1; ring
      | pred k ih =>
        intro n
        have hui : ∀ r, u⁻¹ • φ r = φ (r - tu) := fun r => by
          rw [inv_smul_eq_iff, hu]; congr 1; ring
        rw [zpow_sub_one, mul_smul, hui, ih]; congr 1; ring
    have hxy_c : Commute x y := hz3.1
    have hxz_c : Commute x z := hz3.2.1
    have hyz_c : Commute y z := hz3.2.2.1
    by_cases htx0 : tx = 0
    · by_cases hty0 : ty = 0
      · refine ⟨x * x, y * y, ⟨by simpa [htx0] using hx2 0, by simpa [htx0] using hx2 1⟩,
          ⟨by simpa [hty0] using hy2 0, by simpa [hty0] using hy2 1⟩, ?_, ?_⟩
        · exact ((hxy_c.pow_left 2).pow_right 2).eq |> fun h => by simpa [sq] using h
        · intro a b hab
          have h1 : x ^ (2 * a) * y ^ (2 * b) * z ^ (0 : ℤ) = 1 := by
            have hx' : (x * x) ^ a = x ^ (2 * a) := by rw [← zpow_two, ← zpow_mul]
            have hy' : (y * y) ^ b = y ^ (2 * b) := by rw [← zpow_two, ← zpow_mul]
            simpa [hx', hy'] using hab
          obtain ⟨ha, hb, _⟩ := hz3.2.2.2 (2 * a) (2 * b) 0 h1
          omega
      · set p := x * x
        set q := (y * y) ^ tz * (z * z) ^ (-ty)
        have hq_act : ∀ n, q • φ n = φ n := fun n => by
          simp only [q, mul_smul, hpow_trans _ _ hz2, hpow_trans _ _ hy2]
          congr 1; ring
        refine ⟨p, q, ⟨by simpa [htx0] using hx2 0, by simpa [htx0] using hx2 1⟩,
          ⟨hq_act 0, hq_act 1⟩, ?_, ?_⟩
        · have c1 : Commute p (y * y) := by simpa [p, sq] using (hxy_c.pow_left 2).pow_right 2
          have c2 : Commute p (z * z) := by simpa [p, sq] using (hxz_c.pow_left 2).pow_right 2
          exact ((c1.zpow_right tz).mul_right (c2.zpow_right (-ty))).eq
        · intro a b hab
          have c_yz2 : Commute (y * y) (z * z) := by
            simpa [sq] using (hyz_c.pow_left 2).pow_right 2
          have hqb : q ^ b = y ^ (2 * tz * b) * z ^ (-2 * ty * b) := by
            have h1 : q ^ b = ((y * y) ^ tz) ^ b * ((z * z) ^ (-ty)) ^ b :=
              ((c_yz2.zpow_left tz).zpow_right (-ty)).mul_zpow b
            rw [h1, ← zpow_mul, ← zpow_mul, ← zpow_two, ← zpow_two, ← zpow_mul, ← zpow_mul]
            congr 1 <;> congr 1 <;> ring
          have hpa : p ^ a = x ^ (2 * a) := by simp only [p, ← zpow_two, ← zpow_mul]
          rw [hpa, hqb, ← mul_assoc] at hab
          obtain ⟨ha, hb1, hb2⟩ := hz3.2.2.2 (2 * a) (2 * tz * b) (-2 * ty * b) hab
          have hb0 : b = 0 := (mul_eq_zero.mp (by linarith : ty * b = 0)).resolve_left hty0
          omega
    · set p := (x * x) ^ ty * (y * y) ^ (-tx)
      set q := (x * x) ^ tz * (z * z) ^ (-tx)
      have hp_act : ∀ n, p • φ n = φ n := fun n => by
        simp only [p, mul_smul, hpow_trans _ _ hy2, hpow_trans _ _ hx2]
        congr 1; ring
      have hq_act : ∀ n, q • φ n = φ n := fun n => by
        simp only [q, mul_smul, hpow_trans _ _ hz2, hpow_trans _ _ hx2]
        congr 1; ring
      have c_xy2 : Commute (x * x) (y * y) := by simpa [sq] using (hxy_c.pow_left 2).pow_right 2
      have c_xz2 : Commute (x * x) (z * z) := by simpa [sq] using (hxz_c.pow_left 2).pow_right 2
      have c_yz2 : Commute (y * y) (z * z) := by simpa [sq] using (hyz_c.pow_left 2).pow_right 2
      refine ⟨p, q, ⟨hp_act 0, hp_act 1⟩, ⟨hq_act 0, hq_act 1⟩, ?_, ?_⟩
      · have cp1 : Commute p (x * x) :=
          ((Commute.refl (x * x)).zpow_left ty).mul_left (c_xy2.symm.zpow_left (-tx))
        have cp2 : Commute p (z * z) :=
          (c_xz2.zpow_left ty).mul_left (c_yz2.zpow_left (-tx))
        exact ((cp1.zpow_right tz).mul_right (cp2.zpow_right (-tx))).eq
      · intro a b hab
        have hpa : p ^ a = x ^ (2 * ty * a) * y ^ (-2 * tx * a) := by
          have h1 : p ^ a = ((x * x) ^ ty) ^ a * ((y * y) ^ (-tx)) ^ a :=
            ((c_xy2.zpow_left ty).zpow_right (-tx)).mul_zpow a
          rw [h1, ← zpow_mul, ← zpow_mul, ← zpow_two, ← zpow_two, ← zpow_mul, ← zpow_mul]
          congr 1 <;> congr 1 <;> ring
        have hqb : q ^ b = x ^ (2 * tz * b) * z ^ (-2 * tx * b) := by
          have h1 : q ^ b = ((x * x) ^ tz) ^ b * ((z * z) ^ (-tx)) ^ b :=
            ((c_xz2.zpow_left tz).zpow_right (-tx)).mul_zpow b
          rw [h1, ← zpow_mul, ← zpow_mul, ← zpow_two, ← zpow_two, ← zpow_mul, ← zpow_mul]
          congr 1 <;> congr 1 <;> ring
        have hcomb : p ^ a * q ^ b =
            x ^ (2 * ty * a + 2 * tz * b) * y ^ (-2 * tx * a) * z ^ (-2 * tx * b) := by
          rw [hpa, hqb]
          have c_yx : Commute (y ^ (-2 * tx * a)) (x ^ (2 * tz * b)) :=
            (hxy_c.symm.zpow_left _).zpow_right _
          calc x ^ (2 * ty * a) * y ^ (-2 * tx * a) * (x ^ (2 * tz * b) * z ^ (-2 * tx * b))
              = x ^ (2 * ty * a) * (y ^ (-2 * tx * a) * x ^ (2 * tz * b)) * z ^ (-2 * tx * b) := by
                group
            _ = x ^ (2 * ty * a) * (x ^ (2 * tz * b) * y ^ (-2 * tx * a)) * z ^ (-2 * tx * b) := by
                rw [c_yx.eq]
            _ = (x ^ (2 * ty * a) * x ^ (2 * tz * b)) * y ^ (-2 * tx * a) * z ^ (-2 * tx * b) := by
                group
            _ = x ^ (2 * ty * a + 2 * tz * b) * y ^ (-2 * tx * a) * z ^ (-2 * tx * b) := by
                rw [zpow_add]
        rw [hcomb] at hab
        obtain ⟨_, ha1, hb1⟩ := hz3.2.2.2 _ _ _ hab
        have ha0 : a = 0 := (mul_eq_zero.mp (by linarith : tx * a = 0)).resolve_left htx0
        have hb0 : b = 0 := (mul_eq_zero.mp (by linarith : tx * b = 0)).resolve_left htx0
        exact ⟨ha0, hb0⟩

private lemma elliptic_of_centralizer {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    (hT : T.IsTree) (hact : ∀ (g : G) (u v : V), T.Adj u v → T.Adj (g • u) (g • v))
    (hnoinv : ∀ (g : G) (u v : V), T.Adj u v → ¬ (g • u = v ∧ g • v = u))
    (hedge : ∀ u v : V, T.Adj u v →
      NoZ2OrAbelian (MulAction.stabilizer G u ⊓ MulAction.stabilizer G v))
    {g x y z u v : G}
    (hx : x * g = g * x) (hy : y * g = g * y) (hz : z * g = g * z) (hz3 : Z3Indep x y z)
    (hu : u * g = g * u) (hv : v * g = g * v) (hw3 : w3 u v ≠ 1) :
    ∃ p : V, g • p = p := by
  by_contra hnofix
  obtain ⟨u₀, v₀, hadj, hcomm2, hz2_ex⟩ :=
    hyperbolic_centralizer_edge hT hact hnoinv hnofix
  rcases hedge u₀ v₀ hadj with hno | hab
  · obtain ⟨p, q, hp, hq, hz2⟩ := hz2_ex x y z hx hy hz hz3
    obtain ⟨a, b, hne, hrel⟩ := hno p q hp hq hz2.1
    obtain ⟨ha, hb⟩ := hz2.2 a b hrel
    rcases hne with h | h <;> exact h (by assumption)
  · have huu : (u * u) * g = g * (u * u) := by rw [mul_assoc, hu, ← mul_assoc, hu, mul_assoc]
    have hvv : (v * v) * g = g * (v * v) := by rw [mul_assoc, hv, ← mul_assoc, hv, mul_assoc]
    have hd1 := hcomm2 u v (u * u) v hu hv huu hv
    have hd2 := hcomm2 u v u (v * v) hu hv hu hvv
    have hw : w3 u v = 1 := by
      have h := hab _ _ hd1 hd2
      change comm (comm u v) (comm (u * u) v) * comm (comm u v) (comm u (v * v)) *
        (comm (comm u v) (comm (u * u) v))⁻¹ * (comm (comm u v) (comm u (v * v)))⁻¹ = 1
      rw [h]; group
    exact hw3 hw

private lemma unique_fixed_vertex {G V : Type*} [Group G] {T : SimpleGraph V} [MulAction G V]
    (hT : T.IsTree) (hact : ∀ (g : G) (u v : V), T.Adj u v → T.Adj (g • u) (g • v))
    (hedge : ∀ u v : V, T.Adj u v →
      NoZ2OrAbelian (MulAction.stabilizer G u ⊓ MulAction.stabilizer G v))
    {v₁ v₂ : V} {x y u v : G}
    (hx1 : x • v₁ = v₁) (hx2 : x • v₂ = v₂)
    (hy1 : y • v₁ = v₁) (hy2 : y • v₂ = v₂)
    (hu1 : u • v₁ = v₁) (hu2 : u • v₂ = v₂)
    (hv1 : v • v₁ = v₁) (hv2 : v • v₂ = v₂)
    (hz2 : Z2Indep x y) (hnc : u * v ≠ v * u) :
    v₁ = v₂ := by
  by_contra hne
  set W := tpath hT v₁ v₂
  have hpos : 0 < W.length := by
    by_contra h0
    have h0' : W.length = 0 := by omega
    exact hne (SimpleGraph.Walk.eq_of_length_eq_zero h0')
  set w := W.getVert 1
  have hadj : T.Adj v₁ w := by
    have := W.adj_getVert_succ (i := 0) hpos
    simpa [W.getVert_zero] using this
  have hw_mem : w ∈ W.support := SimpleGraph.Walk.getVert_mem_support W 1
  have hxw : x • w = w := isConvex_fix hT hact x v₁ hx1 v₂ hx2 w hw_mem
  have hyw : y • w = w := isConvex_fix hT hact y v₁ hy1 v₂ hy2 w hw_mem
  have huw : u • w = w := isConvex_fix hT hact u v₁ hu1 v₂ hu2 w hw_mem
  have hvw : v • w = w := isConvex_fix hT hact v v₁ hv1 v₂ hv2 w hw_mem
  exact not_noZ2OrAbelian_of_z2_and_noncomm
    (S := MulAction.stabilizer G v₁ ⊓ MulAction.stabilizer G w)
    ⟨hx1, hxw⟩ ⟨hy1, hyw⟩ ⟨hu1, huw⟩ ⟨hv1, hvw⟩ hz2 hnc (hedge v₁ w hadj)


/-! ### Section 7: PresentedGroup helpers for Artin and Pure Artin groups -/

def altWordG {G : Type*} [Group G] (a b : G) : ℕ → G
  | 0 => 1
  | k + 1 => a * altWordG b a k

private lemma fg_lift_of {α G : Type*} [Group G] (f : α → G) (x : α) :
    FreeGroup.lift f (FreeGroup.of x) = f x :=
  congrFun (FreeGroup.lift.symm_apply_apply f) x

private lemma lift_altWord {I G : Type*} [Group G] (f : I → G) (a b : FreeGroup I) :
    ∀ k : ℕ, FreeGroup.lift f (altWord a b k) =
      altWordG (FreeGroup.lift f a) (FreeGroup.lift f b) k
  | 0 => map_one _
  | k + 1 => by
    simp only [altWord, altWordG, map_mul]
    rw [lift_altWord f b a k]

private lemma artin_rel_eq {I : Type*} {m : I → I → ℕ} {i j : I} (hij : i ≠ j) :
    altWordG (PresentedGroup.of (rels := artinRels m) i) (PresentedGroup.of j) (m i j) =
      altWordG (PresentedGroup.of j) (PresentedGroup.of i) (m i j) := by
  have hmem : altWord (FreeGroup.of i) (FreeGroup.of j) (m i j) *
      (altWord (FreeGroup.of j) (FreeGroup.of i) (m i j))⁻¹ ∈ artinRels m :=
    ⟨i, j, hij, rfl⟩
  have h1 : QuotientGroup.mk' (Subgroup.normalClosure (artinRels m))
      (altWord (FreeGroup.of i) (FreeGroup.of j) (m i j) *
        (altWord (FreeGroup.of j) (FreeGroup.of i) (m i j))⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hmem)
  have hq : ∀ w : FreeGroup I,
      QuotientGroup.mk' (Subgroup.normalClosure (artinRels m)) w =
        FreeGroup.lift (PresentedGroup.of (rels := artinRels m)) w := by
    intro w
    change (QuotientGroup.mk' (Subgroup.normalClosure (artinRels m))) w = _
    congr 1
    apply FreeGroup.ext_hom
    intro x
    rfl
  rw [hq, map_mul, map_inv, lift_altWord, lift_altWord] at h1
  simp only [fg_lift_of] at h1
  exact mul_inv_eq_one.mp h1

private lemma artin_rel2 {I : Type*} {m : I → I → ℕ} {i j : I} (hij : i ≠ j) (hm : m i j = 2) :
    (PresentedGroup.of (rels := artinRels m) i) * PresentedGroup.of j =
      PresentedGroup.of j * PresentedGroup.of i := by
  have h := artin_rel_eq (m := m) hij
  rw [hm] at h
  simpa [altWordG] using h

private lemma artin_rel3 {I : Type*} {m : I → I → ℕ} {i j : I} (hij : i ≠ j) (hm : m i j = 3) :
    (PresentedGroup.of (rels := artinRels m) i) * PresentedGroup.of j * PresentedGroup.of i =
      PresentedGroup.of j * PresentedGroup.of i * PresentedGroup.of j := by
  have h := artin_rel_eq (m := m) hij
  rw [hm] at h
  simpa [altWordG, mul_assoc] using h

private lemma artin_rel5 {I : Type*} {m : I → I → ℕ} {i j : I} (hij : i ≠ j) (hm : m i j = 5) :
    (PresentedGroup.of (rels := artinRels m) i) * PresentedGroup.of j * PresentedGroup.of i *
        PresentedGroup.of j * PresentedGroup.of i =
      PresentedGroup.of j * PresentedGroup.of i * PresentedGroup.of j *
        PresentedGroup.of i * PresentedGroup.of j := by
  have h := artin_rel_eq (m := m) hij
  rw [hm] at h
  simpa [altWordG, mul_assoc] using h

def artinHom {I G : Type*} [Group G] (m : I → I → ℕ) (f : I → G)
    (hf : ∀ i j : I, i ≠ j → altWordG (f i) (f j) (m i j) = altWordG (f j) (f i) (m i j)) :
    ArtinGroup m →* G :=
  PresentedGroup.toGroup (f := f) (fun _ hr => by
    rcases hr with ⟨i, j, hij, rfl⟩
    rw [map_mul, map_inv, lift_altWord, lift_altWord]
    simp only [fg_lift_of]
    exact mul_inv_eq_one.mpr (hf i j hij))

private lemma artinHom_of {I G : Type*} [Group G] (m : I → I → ℕ) (f : I → G)
    (hf : ∀ i j : I, i ≠ j → altWordG (f i) (f j) (m i j) = altWordG (f j) (f i) (m i j))
    (i : I) : artinHom m f hf (PresentedGroup.of i) = f i :=
  PresentedGroup.toGroup.of _

private lemma coxeter_sq_eq_one {I : Type*} (m : I → I → ℕ) (i : I) :
    (PresentedGroup.of (rels := coxeterRels m) i) * PresentedGroup.of i = 1 := by
  have hmem : FreeGroup.of i * FreeGroup.of i ∈ coxeterRels m := Or.inr ⟨i, rfl⟩
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hmem)

private lemma artinToCoxeter_of {I : Type*} (m : I → I → ℕ) (i : I) :
    artinToCoxeter m (PresentedGroup.of i) = PresentedGroup.of i := rfl

private lemma of_sq_mem_pure {I : Type*} (m : I → I → ℕ) (i : I) :
    (PresentedGroup.of (rels := artinRels m) i) * PresentedGroup.of i ∈ (artinToCoxeter m).ker := by
  rw [MonoidHom.mem_ker, map_mul, artinToCoxeter_of, coxeter_sq_eq_one]

/-- `PureArtinGroup m` equals the normal closure of `{a_i^2 | i : I}` in `ArtinGroup m`. -/
private lemma pure_eq_normalClosure_sq {I : Type*} (m : I → I → ℕ) :
    (artinToCoxeter m).ker =
      Subgroup.normalClosure { y : ArtinGroup m |
        ∃ i : I, y = PresentedGroup.of i * PresentedGroup.of i } := by
  set N : Subgroup (ArtinGroup m) :=
    Subgroup.normalClosure { y : ArtinGroup m |
      ∃ i : I, y = PresentedGroup.of i * PresentedGroup.of i }
  apply le_antisymm
  · -- Define `ψ : CoxeterGroup m →* ArtinGroup m ⧸ N`
    let ψ : CoxeterGroup m →* ArtinGroup m ⧸ N :=
      PresentedGroup.toGroup (f := fun i => QuotientGroup.mk' N (PresentedGroup.of i))
        (fun r hr => by
          rcases hr with ⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩
          · rw [map_mul, map_inv, lift_altWord, lift_altWord]
            simp only [fg_lift_of]
            have hrel := artin_rel_eq (m := m) hij
            have hmap : ∀ (k : ℕ) (a b : ArtinGroup m),
                altWordG (QuotientGroup.mk' N a) (QuotientGroup.mk' N b) k =
                QuotientGroup.mk' N (altWordG a b k) := by
              intro k
              induction k with
              | zero => intro _ _; exact (map_one _).symm
              | succ k ih =>
                intro a b
                simp only [altWordG, map_mul]
                rw [ih b a]
            rw [hmap, hmap, hrel, mul_inv_cancel]
          · simp only [map_mul, fg_lift_of]
            rw [← map_mul]
            exact (QuotientGroup.eq_one_iff _).mpr
              (Subgroup.subset_normalClosure ⟨i, rfl⟩))
    have hcomp : ψ.comp (artinToCoxeter m) = QuotientGroup.mk' N := by
      apply QuotientGroup.monoidHom_ext
      apply FreeGroup.ext_hom
      intro i
      change ψ (artinToCoxeter m (PresentedGroup.of i)) = QuotientGroup.mk' N (PresentedGroup.of i)
      rw [artinToCoxeter_of]
      exact PresentedGroup.toGroup.of _
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    have h1 : QuotientGroup.mk' N x = 1 := by
      rw [← hcomp, MonoidHom.comp_apply, hx, map_one]
    exact (QuotientGroup.eq_one_iff _).mp h1
  · exact Subgroup.normalClosure_le_normal (fun x hx => by
      rcases hx with ⟨i, rfl⟩; exact of_sq_mem_pure m i)

private lemma map_comm {G H : Type*} [Group G] [Group H] (φ : G →* H) (x y : G) :
    φ (comm x y) = comm (φ x) (φ y) := by
  simp [comm]

private lemma map_w3 {G H : Type*} [Group G] [Group H] (φ : G →* H) (x y : G) :
    φ (w3 x y) = w3 (φ x) (φ y) := by
  simp [w3, map_comm]

private lemma w3_ne_one_of_hom {G H : Type*} [Group G] [Group H] (φ : G →* H) {x y : G}
    (h : w3 (φ x) (φ y) ≠ 1) : w3 x y ≠ 1 := by
  intro heq
  apply h
  rw [← map_w3, heq, map_one]

private lemma noncomm_of_hom {G H : Type*} [Group G] [Group H] (φ : G →* H) {x y : G}
    (h : φ x * φ y ≠ φ y * φ x) : x * y ≠ y * x := by
  intro heq
  apply h
  rw [← map_mul, ← map_mul, heq]

/-! ### Section 8: Winding-number semidirect product group `Wind α` -/

structure Wind (α : Type*) where
  vec : α → ℤ
  perm : Equiv.Perm α

private lemma Wind.ext {α : Type*} {u v : Wind α}
    (hv : ∀ i, u.vec i = v.vec i) (hp : ∀ i, u.perm i = v.perm i) : u = v := by
  cases u; cases v
  simp only [Wind.mk.injEq]
  exact ⟨funext hv, Equiv.ext hp⟩

instance {α : Type*} : Group (Wind α) where
  mul u v := ⟨fun i => u.vec i + v.vec (u.perm.symm i), u.perm * v.perm⟩
  one := ⟨0, 1⟩
  inv u := ⟨fun i => -u.vec (u.perm i), u.perm⁻¹⟩
  mul_assoc u v w := by
    apply Wind.ext
    · intro i
      change u.vec i + v.vec (u.perm.symm i) + w.vec ((u.perm * v.perm).symm i) =
        u.vec i + (v.vec (u.perm.symm i) + w.vec (v.perm.symm (u.perm.symm i)))
      have hs : (u.perm * v.perm).symm i = v.perm.symm (u.perm.symm i) := rfl
      rw [hs, add_assoc]
    · intro i; rfl
  one_mul u := Wind.ext (fun i => zero_add (u.vec i)) (fun i => rfl)
  mul_one u := Wind.ext (fun i => add_zero (u.vec i)) (fun i => rfl)
  inv_mul_cancel u := by
    apply Wind.ext
    · intro i
      change -u.vec (u.perm i) + u.vec ((u.perm⁻¹).symm i) = 0
      change -u.vec (u.perm i) + u.vec (u.perm i) = 0
      ring
    · intro i
      change (u.perm⁻¹ * u.perm) i = i
      rw [inv_mul_cancel]; rfl

private lemma wind_mul_vec_of_perm_one {α : Type*} {u v : Wind α} (hu : u.perm = 1) (i : α) :
    (u * v).vec i = u.vec i + v.vec i := by
  change u.vec i + v.vec (u.perm.symm i) = u.vec i + v.vec i
  rw [hu]; rfl

private lemma wind_zpow_of_perm_one {α : Type*} {u : Wind α} (hu : u.perm = 1) (a : ℤ) :
    (u ^ a).perm = 1 ∧ ∀ i : α, (u ^ a).vec i = a * u.vec i := by
  induction a using Int.induction_on with
  | zero => exact ⟨rfl, fun i => by simp; rfl⟩
  | succ k ih =>
    have hp : (u ^ ((k : ℤ) + 1)).perm = 1 := by
      rw [zpow_add_one]
      change (u ^ (k : ℤ)).perm * u.perm = 1
      rw [ih.1, hu, mul_one]
    refine ⟨hp, fun i => ?_⟩
    rw [zpow_add_one, wind_mul_vec_of_perm_one ih.1, ih.2 i]
    ring
  | pred k ih =>
    have hinv_p : (u⁻¹).perm = 1 := by change u.perm⁻¹ = 1; rw [hu]; rfl
    have hinv_v : ∀ i, (u⁻¹).vec i = -u.vec i := fun i => by
      change -u.vec (u.perm i) = -u.vec i; rw [hu]; rfl
    have hp : (u ^ (-(k : ℤ) - 1)).perm = 1 := by
      rw [zpow_sub_one]
      change (u ^ (-(k : ℤ))).perm * (u⁻¹).perm = 1
      rw [ih.1, hinv_p, mul_one]
    refine ⟨hp, fun i => ?_⟩
    rw [zpow_sub_one, wind_mul_vec_of_perm_one ih.1, ih.2 i, hinv_v i]
    ring

private lemma z2Indep_of_wind_tri {G α : Type*} [Group G] (φ : G →* Wind α) {x y : G}
    (hxy : x * y = y * x)
    (hpx : (φ x).perm = 1) (hpy : (φ y).perm = 1)
    {i j : α}
    (hx_i : (φ x).vec i = 2) (hx_j : (φ x).vec j = 0)
    (hy_j : (φ y).vec j = 2) :
    Z2Indep x y := by
  refine ⟨hxy, fun a b hab => ?_⟩
  have h1 : φ x ^ a * φ y ^ b = 1 := by rw [← map_zpow, ← map_zpow, ← map_mul, hab, map_one]
  obtain ⟨hpa, hva⟩ := wind_zpow_of_perm_one hpx a
  obtain ⟨_, hvb⟩ := wind_zpow_of_perm_one hpy b
  have hj : (φ x ^ a * φ y ^ b).vec j = 0 := by rw [h1]; rfl
  have hi : (φ x ^ a * φ y ^ b).vec i = 0 := by rw [h1]; rfl
  rw [wind_mul_vec_of_perm_one hpa, hva, hvb, hx_j, hy_j] at hj
  have hb : b = 0 := by omega
  rw [wind_mul_vec_of_perm_one hpa, hva, hvb, hx_i, hb] at hi
  omega

private lemma z3Indep_of_wind_tri {G α : Type*} [Group G] (φ : G →* Wind α) {x y z : G}
    (hxy : x * y = y * x) (hxz : x * z = z * x) (hyz : y * z = z * y)
    (hpx : (φ x).perm = 1) (hpy : (φ y).perm = 1) (hpz : (φ z).perm = 1)
    {i j k : α}
    (hx_i : (φ x).vec i = 2) (hx_j : (φ x).vec j = 0) (hx_k : (φ x).vec k = 0)
    (hy_j : (φ y).vec j = 2) (hy_k : (φ y).vec k = 0)
    (hz_k : (φ z).vec k = 2) :
    Z3Indep x y z := by
  refine ⟨hxy, hxz, hyz, fun a b c habc => ?_⟩
  have h1 : φ x ^ a * φ y ^ b * φ z ^ c = 1 := by
    rw [← map_zpow, ← map_zpow, ← map_zpow, ← map_mul, ← map_mul, habc, map_one]
  obtain ⟨hpa, hva⟩ := wind_zpow_of_perm_one hpx a
  obtain ⟨hpb, hvb⟩ := wind_zpow_of_perm_one hpy b
  obtain ⟨_, hvc⟩ := wind_zpow_of_perm_one hpz c
  have hpab : (φ x ^ a * φ y ^ b).perm = 1 := by
    change (φ x ^ a).perm * (φ y ^ b).perm = 1; rw [hpa, hpb, mul_one]
  have hk : (φ x ^ a * φ y ^ b * φ z ^ c).vec k = 0 := by rw [h1]; rfl
  have hj : (φ x ^ a * φ y ^ b * φ z ^ c).vec j = 0 := by rw [h1]; rfl
  have hi : (φ x ^ a * φ y ^ b * φ z ^ c).vec i = 0 := by rw [h1]; rfl
  rw [wind_mul_vec_of_perm_one hpab, wind_mul_vec_of_perm_one hpa, hva, hvb, hvc,
      hx_k, hy_k, hz_k] at hk
  have hc : c = 0 := by omega
  rw [wind_mul_vec_of_perm_one hpab, wind_mul_vec_of_perm_one hpa, hva, hvb, hvc,
      hx_j, hy_j, hc] at hj
  have hb : b = 0 := by omega
  rw [wind_mul_vec_of_perm_one hpab, wind_mul_vec_of_perm_one hpa, hva, hvb, hvc,
      hx_i, hb, hc] at hi
  omega

def involPerm {n : ℕ} (f : Fin n → Fin n) (hf : ∀ i, f (f i) = i) : Equiv.Perm (Fin n) where
  toFun := f
  invFun := f
  left_inv := hf
  right_inv := hf

def windGen {α : Type*} [DecidableEq α] (i₀ : α) (p : Equiv.Perm α) : Wind α :=
  ⟨fun i => if i = i₀ then 1 else 0, p⟩

/-! ### Section 9: Executable positive-braid word rewriters for `H_3` and `B_4` -/

def evalFin3 {G : Type*} [Group G] (g : Fin 3 → G) : List (Fin 3) → G
  | [] => 1
  | a :: l => g a * evalFin3 g l

private lemma evalFin3_append {G : Type*} [Group G] (g : Fin 3 → G) (u v : List (Fin 3)) :
    evalFin3 g (u ++ v) = evalFin3 g u * evalFin3 g v := by
  induction u with
  | nil => simp [evalFin3]
  | cons a tl ih => simp [evalFin3, ih, mul_assoc]

def replaceAt {α : Type*} [DecidableEq α] (w : List α) (pos : ℕ) (pat rep : List α) :
    Option (List α) :=
  let pref := w.take pos
  let rest := w.drop pos
  if rest.take pat.length = pat then
    some (pref ++ rep ++ rest.drop pat.length)
  else
    none

private lemma evalFin3_replaceAt {G : Type*} [Group G] (g : Fin 3 → G)
    {w w' pat rep : List (Fin 3)} {pos : ℕ}
    (hpat : evalFin3 g pat = evalFin3 g rep)
    (h : replaceAt w pos pat rep = some w') :
    evalFin3 g w = evalFin3 g w' := by
  unfold replaceAt at h
  dsimp only at h
  split_ifs at h with htake
  · cases h
    have hw : w = w.take pos ++ (w.drop pos).take pat.length ++ (w.drop pos).drop pat.length := by
      rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
    conv_lhs => rw [hw, htake]
    simp only [evalFin3_append, hpat]

def h3PatRep : ℕ → List (Fin 3) × List (Fin 3)
  | 0 => ([0, 2], [2, 0])
  | 1 => ([2, 0], [0, 2])
  | 2 => ([0, 1, 0], [1, 0, 1])
  | 3 => ([1, 0, 1], [0, 1, 0])
  | 4 => ([1, 2, 1, 2, 1], [2, 1, 2, 1, 2])
  | _ => ([2, 1, 2, 1, 2], [1, 2, 1, 2, 1])

def applyH3Moves (w : List (Fin 3)) : List (ℕ × ℕ) → Option (List (Fin 3))
  | [] => some w
  | (pos, k) :: rest =>
    match replaceAt w pos (h3PatRep k).1 (h3PatRep k).2 with
    | none => none
    | some w' => applyH3Moves w' rest

private lemma applyH3Moves_sound {G : Type*} [Group G] (g : Fin 3 → G)
    (h02 : g 0 * g 2 = g 2 * g 0)
    (h01 : g 0 * g 1 * g 0 = g 1 * g 0 * g 1)
    (h12 : g 1 * g 2 * g 1 * g 2 * g 1 = g 2 * g 1 * g 2 * g 1 * g 2) :
    ∀ (moves : List (ℕ × ℕ)) {w w' : List (Fin 3)},
      applyH3Moves w moves = some w' → evalFin3 g w = evalFin3 g w'
  | [], _, _, h => by cases h; rfl
  | (pos, k) :: rest, w, w', h => by
    simp only [applyH3Moves] at h
    cases hstep : replaceAt w pos (h3PatRep k).1 (h3PatRep k).2 with
    | none => rw [hstep] at h; cases h
    | some w₁ =>
      rw [hstep] at h
      have hpr : evalFin3 g (h3PatRep k).1 = evalFin3 g (h3PatRep k).2 := by
        match k with
        | 0 => simpa [h3PatRep, evalFin3, mul_assoc] using h02
        | 1 => simpa [h3PatRep, evalFin3, mul_assoc] using h02.symm
        | 2 => simpa [h3PatRep, evalFin3, mul_assoc] using h01
        | 3 => simpa [h3PatRep, evalFin3, mul_assoc] using h01.symm
        | 4 => simpa [h3PatRep, evalFin3, mul_assoc] using h12
        | _ + 5 => simpa [h3PatRep, evalFin3, mul_assoc] using h12.symm
      exact (evalFin3_replaceAt g hpr hstep).trans (applyH3Moves_sound g h02 h01 h12 rest h)

def b4PatRep : ℕ → List (Fin 3) × List (Fin 3)
  | 0 => ([0, 2], [2, 0])
  | 1 => ([2, 0], [0, 2])
  | 2 => ([0, 1, 0], [1, 0, 1])
  | 3 => ([1, 0, 1], [0, 1, 0])
  | 4 => ([1, 2, 1], [2, 1, 2])
  | _ => ([2, 1, 2], [1, 2, 1])

def applyB4Moves (w : List (Fin 3)) : List (ℕ × ℕ) → Option (List (Fin 3))
  | [] => some w
  | (pos, k) :: rest =>
    match replaceAt w pos (b4PatRep k).1 (b4PatRep k).2 with
    | none => none
    | some w' => applyB4Moves w' rest

private lemma applyB4Moves_sound {G : Type*} [Group G] (g : Fin 3 → G)
    (h02 : g 0 * g 2 = g 2 * g 0)
    (h01 : g 0 * g 1 * g 0 = g 1 * g 0 * g 1)
    (h12 : g 1 * g 2 * g 1 = g 2 * g 1 * g 2) :
    ∀ (moves : List (ℕ × ℕ)) {w w' : List (Fin 3)},
      applyB4Moves w moves = some w' → evalFin3 g w = evalFin3 g w'
  | [], _, _, h => by cases h; rfl
  | (pos, k) :: rest, w, w', h => by
    simp only [applyB4Moves] at h
    cases hstep : replaceAt w pos (b4PatRep k).1 (b4PatRep k).2 with
    | none => rw [hstep] at h; cases h
    | some w₁ =>
      rw [hstep] at h
      have hpr : evalFin3 g (b4PatRep k).1 = evalFin3 g (b4PatRep k).2 := by
        match k with
        | 0 => simpa [b4PatRep, evalFin3, mul_assoc] using h02
        | 1 => simpa [b4PatRep, evalFin3, mul_assoc] using h02.symm
        | 2 => simpa [b4PatRep, evalFin3, mul_assoc] using h01
        | 3 => simpa [b4PatRep, evalFin3, mul_assoc] using h01.symm
        | 4 => simpa [b4PatRep, evalFin3, mul_assoc] using h12
        | _ + 5 => simpa [b4PatRep, evalFin3, mul_assoc] using h12.symm
      exact (evalFin3_replaceAt g hpr hstep).trans (applyB4Moves_sound g h02 h01 h12 rest h)

private lemma evalFin3_rev_mul_eq_one {G : Type*} [Group G] (g : Fin 3 → G)
    (hsq : ∀ i : Fin 3, g i * g i = 1) :
    ∀ w : List (Fin 3), evalFin3 g w * evalFin3 g w.reverse = 1
  | [] => by simp [evalFin3]
  | a :: tl => by
    simp only [evalFin3, List.reverse_cons, evalFin3_append]
    calc g a * evalFin3 g tl * (evalFin3 g tl.reverse * (g a * 1))
        = g a * (evalFin3 g tl * evalFin3 g tl.reverse) * g a := by group
      _ = g a * 1 * g a := by rw [evalFin3_rev_mul_eq_one g hsq tl]
      _ = 1 := by rw [mul_one, hsq a]

/-! ### Section 10: `H_3` package (`PBH_3`) -/

def h3Tab0 : List (Fin 15) := [0, 10, 2, 4, 3, 6, 5, 8, 7, 11, 1, 9, 13, 12, 14]
def h3Tab1 : List (Fin 15) := [10, 1, 3, 2, 4, 7, 11, 5, 9, 8, 0, 6, 12, 14, 13]
def h3Tab2 : List (Fin 15) := [0, 7, 2, 5, 6, 3, 4, 1, 10, 12, 8, 13, 9, 11, 14]

def h3F0 (i : Fin 15) : Fin 15 := h3Tab0.getD i.val i
def h3F1 (i : Fin 15) : Fin 15 := h3Tab1.getD i.val i
def h3F2 (i : Fin 15) : Fin 15 := h3Tab2.getD i.val i

private lemma h3F0_invol : ∀ i : Fin 15, h3F0 (h3F0 i) = i := by decide
private lemma h3F1_invol : ∀ i : Fin 15, h3F1 (h3F1 i) = i := by decide
private lemma h3F2_invol : ∀ i : Fin 15, h3F2 (h3F2 i) = i := by decide

def h3WindGen : Fin 3 → Wind (Fin 15)
  | ⟨0, _⟩ => windGen 0 (involPerm h3F0 h3F0_invol)
  | ⟨1, _⟩ => windGen 1 (involPerm h3F1 h3F1_invol)
  | ⟨2, _⟩ => windGen 2 (involPerm h3F2 h3F2_invol)

private lemma h3Wind_rel (i j : Fin 3) (hij : i ≠ j) :
    altWordG (h3WindGen i) (h3WindGen j) (coxeterH3 i j) =
      altWordG (h3WindGen j) (h3WindGen i) (coxeterH3 i j) := by
  fin_cases i <;> fin_cases j
  all_goals first | exact absurd rfl hij | apply Wind.ext <;> decide

def h3WindHom : ArtinGroup coxeterH3 →* Wind (Fin 15) :=
  artinHom coxeterH3 h3WindGen h3Wind_rel

def mat3 (r0 r1 r2 : Fin 3 → ZMod 11) : Matrix (Fin 3) (Fin 3) (ZMod 11) :=
  Matrix.of (fun i => match i with | ⟨0, _⟩ => r0 | ⟨1, _⟩ => r1 | ⟨2, _⟩ => r2)

def h3M0 : Matrix (Fin 3) (Fin 3) (ZMod 11) := !![10, 3, 0; 0, 3, 0; 0, 0, 3]
def h3M1 : Matrix (Fin 3) (Fin 3) (ZMod 11) := !![3, 0, 0; 1, 10, 5; 0, 0, 3]
def h3M2 : Matrix (Fin 3) (Fin 3) (ZMod 11) := !![3, 0, 0; 0, 3, 0; 0, 1, 10]
def h3M0i : Matrix (Fin 3) (Fin 3) (ZMod 11) := !![10, 1, 0; 0, 4, 0; 0, 0, 4]
def h3M1i : Matrix (Fin 3) (Fin 3) (ZMod 11) := !![4, 0, 0; 4, 10, 9; 0, 0, 4]
def h3M2i : Matrix (Fin 3) (Fin 3) (ZMod 11) := !![4, 0, 0; 0, 4, 0; 0, 4, 10]

private lemma h3M0_vi : h3M0 * h3M0i = 1 := by decide
private lemma h3M0_iv : h3M0i * h3M0 = 1 := by decide
private lemma h3M1_vi : h3M1 * h3M1i = 1 := by decide
private lemma h3M1_iv : h3M1i * h3M1 = 1 := by decide
private lemma h3M2_vi : h3M2 * h3M2i = 1 := by decide
private lemma h3M2_iv : h3M2i * h3M2 = 1 := by decide

def h3HeckeGen : Fin 3 → (Matrix (Fin 3) (Fin 3) (ZMod 11))ˣ
  | ⟨0, _⟩ => ⟨h3M0, h3M0i, h3M0_vi, h3M0_iv⟩
  | ⟨1, _⟩ => ⟨h3M1, h3M1i, h3M1_vi, h3M1_iv⟩
  | ⟨2, _⟩ => ⟨h3M2, h3M2i, h3M2_vi, h3M2_iv⟩

private lemma h3Hecke_rel (i j : Fin 3) (hij : i ≠ j) :
    altWordG (h3HeckeGen i) (h3HeckeGen j) (coxeterH3 i j) =
      altWordG (h3HeckeGen j) (h3HeckeGen i) (coxeterH3 i j) := by
  fin_cases i <;> fin_cases j
  all_goals first | exact absurd rfl hij | (apply Units.ext; decide)

def h3HeckeHom : ArtinGroup coxeterH3 →* (Matrix (Fin 3) (Fin 3) (ZMod 11))ˣ :=
  artinHom coxeterH3 h3HeckeGen h3Hecke_rel

def h3WordD3 : List (Fin 3) := [0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2]
def h3WordD3Rev : List (Fin 3) := [2, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 0]

def h3MovesA0 : List (ℕ × ℕ) :=
  [(3, 1), (1, 2), (9, 1), (7, 2), (3, 4), (7, 1), (8, 5), (12, 3), (14, 0), (6, 3), (8, 0), (2, 0)]
def h3MovesA2 : List (ℕ × ℕ) :=
  [(0, 1), (6, 1), (4, 2), (12, 1), (10, 2), (6, 4), (5, 0), (1, 5), (5, 3), (10, 1),
   (7, 0), (8, 2), (10, 4), (9, 0), (4, 1), (5, 5), (9, 3), (11, 0), (3, 3), (5, 0)]
def h3MovesRev : List (ℕ × ℕ) :=
  [(2, 1), (0, 2), (8, 1), (6, 2), (2, 4), (1, 0), (6, 1), (7, 5), (5, 3), (4, 1),
   (2, 2), (7, 0), (11, 3), (10, 1), (8, 2), (4, 4), (3, 0), (8, 1), (13, 0), (9, 5),
   (7, 3), (9, 0), (6, 1), (4, 2), (0, 4), (4, 1), (5, 5), (9, 3), (8, 1), (3, 3), (2, 1)]

private lemma h3_a0_comm_D3 :
    let a : Fin 3 → ArtinGroup coxeterH3 := PresentedGroup.of
    let D3 := (a 0 * a 1 * a 2) ^ 5
    a 0 * D3 = D3 * a 0 := by
  intro a D3
  have h02 : a 0 * a 2 = a 2 * a 0 := artin_rel2 (by decide) rfl
  have h01 : a 0 * a 1 * a 0 = a 1 * a 0 * a 1 := artin_rel3 (by decide) rfl
  have h12 : a 1 * a 2 * a 1 * a 2 * a 1 = a 2 * a 1 * a 2 * a 1 * a 2 := artin_rel5 (by decide) rfl
  have h := applyH3Moves_sound a h02 h01 h12 h3MovesA0
    (w := 0 :: h3WordD3) (w' := h3WordD3 ++ [0]) (by decide)
  simpa [D3, h3WordD3, evalFin3, pow_succ, mul_assoc] using h

private lemma h3_a2_comm_D3 :
    let a : Fin 3 → ArtinGroup coxeterH3 := PresentedGroup.of
    let D3 := (a 0 * a 1 * a 2) ^ 5
    a 2 * D3 = D3 * a 2 := by
  intro a D3
  have h02 : a 0 * a 2 = a 2 * a 0 := artin_rel2 (by decide) rfl
  have h01 : a 0 * a 1 * a 0 = a 1 * a 0 * a 1 := artin_rel3 (by decide) rfl
  have h12 : a 1 * a 2 * a 1 * a 2 * a 1 = a 2 * a 1 * a 2 * a 1 * a 2 := artin_rel5 (by decide) rfl
  have h := applyH3Moves_sound a h02 h01 h12 h3MovesA2
    (w := 2 :: h3WordD3) (w' := h3WordD3 ++ [2]) (by decide)
  simpa [D3, h3WordD3, evalFin3, pow_succ, mul_assoc] using h

private lemma h3_D3_sq_pure :
    let a : Fin 3 → ArtinGroup coxeterH3 := PresentedGroup.of
    (a 0 * a 1 * a 2) ^ 10 ∈ (artinToCoxeter coxeterH3).ker := by
  intro a
  rw [MonoidHom.mem_ker]
  let s : Fin 3 → CoxeterGroup coxeterH3 := PresentedGroup.of
  have h02 : s 0 * s 2 = s 2 * s 0 := by
    have := congrArg (artinToCoxeter coxeterH3)
      (artin_rel2 (m := coxeterH3) (i := 0) (j := 2) (by decide) rfl)
    simpa [s, artinToCoxeter_of] using this
  have h01 : s 0 * s 1 * s 0 = s 1 * s 0 * s 1 := by
    have := congrArg (artinToCoxeter coxeterH3)
      (artin_rel3 (m := coxeterH3) (i := 0) (j := 1) (by decide) rfl)
    simpa [s, artinToCoxeter_of] using this
  have h12 : s 1 * s 2 * s 1 * s 2 * s 1 = s 2 * s 1 * s 2 * s 1 * s 2 := by
    have := congrArg (artinToCoxeter coxeterH3)
      (artin_rel5 (m := coxeterH3) (i := 1) (j := 2) (by decide) rfl)
    simpa [s, artinToCoxeter_of] using this
  have hrev := applyH3Moves_sound s h02 h01 h12 h3MovesRev
    (w := h3WordD3) (w' := h3WordD3Rev) (by decide)
  have hpal : h3WordD3.reverse = h3WordD3Rev := by decide
  have hmul : evalFin3 s h3WordD3 * evalFin3 s h3WordD3 = 1 := by
    conv_lhs => arg 2; rw [hrev, ← hpal]
    exact evalFin3_rev_mul_eq_one s (coxeter_sq_eq_one coxeterH3) h3WordD3
  have hev : evalFin3 s h3WordD3 = (s 0 * s 1 * s 2) ^ 5 := by
    simp [h3WordD3, evalFin3, pow_succ, mul_assoc]
  rw [hev] at hmul
  have h10 : (s 0 * s 1 * s 2) ^ 10 = (s 0 * s 1 * s 2) ^ 5 * (s 0 * s 1 * s 2) ^ 5 := by
    rw [← pow_add]
  simp only [map_pow, map_mul, a, artinToCoxeter_of]
  change (s 0 * s 1 * s 2) ^ 10 = 1
  rw [h10]; exact hmul

private lemma h3_a1_comm_D3 :
    let a : Fin 3 → ArtinGroup coxeterH3 := PresentedGroup.of
    let D3 := (a 0 * a 1 * a 2) ^ 5
    a 1 * D3 = D3 * a 1 := by
  intro a D3
  have h012 : (a 0 * a 1 * a 2) * D3 = D3 * (a 0 * a 1 * a 2) := by
    simp [D3, ← pow_succ', ← pow_succ]
  have hc0 : a 0 * D3 = D3 * a 0 := h3_a0_comm_D3
  have hc2 : a 2 * D3 = D3 * a 2 := h3_a2_comm_D3
  have h0i : (a 0)⁻¹ * D3 = D3 * (a 0)⁻¹ := by
    calc (a 0)⁻¹ * D3 = (a 0)⁻¹ * (D3 * a 0) * (a 0)⁻¹ := by group
      _ = (a 0)⁻¹ * (a 0 * D3) * (a 0)⁻¹ := by rw [hc0]
      _ = D3 * (a 0)⁻¹ := by group
  have h2i : (a 2)⁻¹ * D3 = D3 * (a 2)⁻¹ := by
    calc (a 2)⁻¹ * D3 = (a 2)⁻¹ * (D3 * a 2) * (a 2)⁻¹ := by group
      _ = (a 2)⁻¹ * (a 2 * D3) * (a 2)⁻¹ := by rw [hc2]
      _ = D3 * (a 2)⁻¹ := by group
  have ha1 : a 1 = (a 0)⁻¹ * (a 0 * a 1 * a 2) * (a 2)⁻¹ := by group
  rw [ha1]
  calc (a 0)⁻¹ * (a 0 * a 1 * a 2) * (a 2)⁻¹ * D3
      = (a 0)⁻¹ * (a 0 * a 1 * a 2) * ((a 2)⁻¹ * D3) := by group
    _ = (a 0)⁻¹ * ((a 0 * a 1 * a 2) * D3) * (a 2)⁻¹ := by rw [h2i]; group
    _ = ((a 0)⁻¹ * D3) * (a 0 * a 1 * a 2) * (a 2)⁻¹ := by rw [h012]; group
    _ = D3 * ((a 0)⁻¹ * (a 0 * a 1 * a 2) * (a 2)⁻¹) := by rw [h0i]; group

private lemma h3_z01_comm_01 :
    let a : Fin 3 → ArtinGroup coxeterH3 := PresentedGroup.of
    let z01 := (a 0 * a 1) ^ 3
    a 0 * z01 = z01 * a 0 ∧ a 1 * z01 = z01 * a 1 := by
  intro a z01
  have h01 : a 0 * a 1 * a 0 = a 1 * a 0 * a 1 := artin_rel3 (by decide) rfl
  have h1 : a 0 * (a 0 * a 1 * a 0) = (a 0 * a 1 * a 0) * a 1 := by
    calc a 0 * (a 0 * a 1 * a 0) = a 0 * (a 1 * a 0 * a 1) := by rw [h01]
      _ = (a 0 * a 1 * a 0) * a 1 := by group
  have h2 : a 1 * (a 0 * a 1 * a 0) = (a 0 * a 1 * a 0) * a 0 := by
    calc a 1 * (a 0 * a 1 * a 0) = (a 1 * a 0 * a 1) * a 0 := by group
      _ = (a 0 * a 1 * a 0) * a 0 := by rw [← h01]
  have hz : z01 = (a 0 * a 1 * a 0) * (a 0 * a 1 * a 0) := by
    calc z01 = a 0 * a 1 * a 0 * (a 1 * a 0 * a 1) := by simp [z01, pow_succ, mul_assoc]
      _ = (a 0 * a 1 * a 0) * (a 0 * a 1 * a 0) := by rw [← h01]
  rw [hz]
  constructor
  · calc a 0 * ((a 0 * a 1 * a 0) * (a 0 * a 1 * a 0))
        = (a 0 * (a 0 * a 1 * a 0)) * (a 0 * a 1 * a 0) := by group
      _ = (a 0 * a 1 * a 0) * (a 1 * (a 0 * a 1 * a 0)) := by rw [h1]; group
      _ = ((a 0 * a 1 * a 0) * (a 0 * a 1 * a 0)) * a 0 := by rw [h2]; group
  · calc a 1 * ((a 0 * a 1 * a 0) * (a 0 * a 1 * a 0))
        = (a 1 * (a 0 * a 1 * a 0)) * (a 0 * a 1 * a 0) := by group
      _ = (a 0 * a 1 * a 0) * (a 0 * (a 0 * a 1 * a 0)) := by rw [h2]; group
      _ = ((a 0 * a 1 * a 0) * (a 0 * a 1 * a 0)) * a 1 := by rw [h1]; group

private lemma h3_wind_evals :
    let a : Fin 3 → ArtinGroup coxeterH3 := PresentedGroup.of
    let a0sq := a 0 * a 0
    let a2sq := a 2 * a 2
    let z01 := (a 0 * a 1) ^ 3
    let D3sq := (a 0 * a 1 * a 2) ^ 10
    (h3WindHom a0sq).perm = 1 ∧ (h3WindHom a2sq).perm = 1 ∧
    (h3WindHom z01).perm = 1 ∧ (h3WindHom D3sq).perm = 1 ∧
    (h3WindHom a0sq).vec 0 = 2 ∧ (h3WindHom a0sq).vec 1 = 0 ∧ (h3WindHom a0sq).vec 2 = 0 ∧
    (h3WindHom a2sq).vec 2 = 2 ∧ (h3WindHom a2sq).vec 1 = 0 ∧
    (h3WindHom z01).vec 1 = 2 ∧ (h3WindHom z01).vec 2 = 0 ∧
    (h3WindHom D3sq).vec 1 = 2 ∧ (h3WindHom D3sq).vec 2 = 2 := by
  intro a a0sq a2sq z01 D3sq
  have ha : ∀ i, h3WindHom (a i) = h3WindGen i := artinHom_of _ _ _
  simp only [a0sq, a2sq, z01, D3sq, map_mul, map_pow, ha]
  have hc5 : (h3WindGen 0 * h3WindGen 1 * h3WindGen 2) ^ 5 = ⟨fun _ => 1, 1⟩ := by
    apply Wind.ext <;> decide
  have h10 : (h3WindGen 0 * h3WindGen 1 * h3WindGen 2) ^ 10 =
      (⟨fun _ => 1, 1⟩ : Wind (Fin 15)) * ⟨fun _ => 1, 1⟩ := by
    rw [show (10 : ℕ) = 5 + 5 from rfl, pow_add, hc5]
  rw [h10]
  refine ⟨Equiv.ext (by decide), Equiv.ext (by decide), Equiv.ext (by decide),
    Equiv.ext (by decide), by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private lemma h3_hecke_evals :
    let a : Fin 3 → ArtinGroup coxeterH3 := PresentedGroup.of
    let a0sq := a 0 * a 0
    let a1sq := a 1 * a 1
    let a2sq := a 2 * a 2
    let z01 := (a 0 * a 1) ^ 3
    w3 (h3HeckeHom z01) (h3HeckeHom a2sq) ≠ 1 ∧
    w3 (h3HeckeHom a0sq) (h3HeckeHom a1sq) ≠ 1 ∧
    h3HeckeHom a0sq * h3HeckeHom a1sq ≠ h3HeckeHom a1sq * h3HeckeHom a0sq := by
  intro a a0sq a1sq a2sq z01
  have ha : ∀ i, h3HeckeHom (a i) = h3HeckeGen i := artinHom_of _ _ _
  simp only [a0sq, a1sq, a2sq, z01, map_mul, map_pow, ha]
  refine ⟨?_, ?_, ?_⟩
  · intro h; exact absurd (congrArg Units.val h) (by decide)
  · intro h; exact absurd (congrArg Units.val h) (by decide)
  · intro h; exact absurd (congrArg Units.val h) (by decide)

/-! ### Section 11: `H_4` package (`PBH_4`) -/

def h4Tab0 : List (Fin 60) :=
  [0, 10, 2, 3, 4, 6, 5, 8, 7, 26, 1, 12, 11, 14, 13, 27, 17, 16, 19, 18,
   21, 20, 23, 22, 25, 24, 9, 15, 28, 29, 30, 32, 31, 34, 33, 36, 35, 37, 38, 39,
   40, 47, 42, 45, 44, 43, 52, 41, 51, 50, 49, 48, 46, 54, 53, 56, 55, 57, 58, 59]
def h4Tab1 : List (Fin 60) :=
  [12, 1, 7, 3, 5, 4, 24, 2, 9, 8, 11, 10, 0, 15, 14, 13, 18, 17, 16, 29,
   20, 33, 22, 35, 6, 25, 26, 28, 27, 19, 31, 30, 50, 21, 39, 23, 37, 36, 38, 34,
   41, 40, 43, 42, 44, 46, 45, 48, 47, 49, 32, 51, 52, 55, 54, 53, 57, 56, 58, 59]
def h4Tab2 : List (Fin 60) :=
  [0, 7, 2, 4, 3, 5, 6, 1, 10, 15, 8, 13, 14, 11, 12, 9, 16, 17, 20, 21,
   18, 19, 24, 25, 22, 23, 27, 26, 28, 30, 29, 33, 34, 31, 32, 35, 36, 38, 37, 40,
   39, 50, 44, 43, 42, 45, 54, 49, 48, 47, 41, 51, 53, 52, 46, 55, 56, 58, 57, 59]
def h4Tab3 : List (Fin 60) :=
  [0, 1, 4, 3, 2, 7, 8, 5, 6, 24, 10, 11, 12, 16, 17, 18, 13, 14, 15, 27,
   22, 23, 20, 21, 9, 26, 25, 19, 29, 28, 30, 31, 32, 35, 36, 33, 34, 39, 44, 37,
   42, 43, 40, 41, 38, 47, 48, 45, 46, 49, 50, 52, 51, 53, 54, 55, 56, 57, 59, 58]

def h4F0 (i : Fin 60) : Fin 60 := h4Tab0.getD i.val i
def h4F1 (i : Fin 60) : Fin 60 := h4Tab1.getD i.val i
def h4F2 (i : Fin 60) : Fin 60 := h4Tab2.getD i.val i
def h4F3 (i : Fin 60) : Fin 60 := h4Tab3.getD i.val i

private lemma h4F0_invol : ∀ i : Fin 60, h4F0 (h4F0 i) = i := by decide
private lemma h4F1_invol : ∀ i : Fin 60, h4F1 (h4F1 i) = i := by decide
private lemma h4F2_invol : ∀ i : Fin 60, h4F2 (h4F2 i) = i := by decide
private lemma h4F3_invol : ∀ i : Fin 60, h4F3 (h4F3 i) = i := by decide

def h4WindGen : Fin 4 → Wind (Fin 60)
  | ⟨0, _⟩ => windGen 0 (involPerm h4F0 h4F0_invol)
  | ⟨1, _⟩ => windGen 1 (involPerm h4F1 h4F1_invol)
  | ⟨2, _⟩ => windGen 2 (involPerm h4F2 h4F2_invol)
  | ⟨3, _⟩ => windGen 3 (involPerm h4F3 h4F3_invol)

private lemma h4Wind_rel (i j : Fin 4) (hij : i ≠ j) :
    altWordG (h4WindGen i) (h4WindGen j) (coxeterH4 i j) =
      altWordG (h4WindGen j) (h4WindGen i) (coxeterH4 i j) := by
  fin_cases i <;> fin_cases j
  all_goals first | exact absurd rfl hij | apply Wind.ext <;> decide

def h4WindHom : ArtinGroup coxeterH4 →* Wind (Fin 60) :=
  artinHom coxeterH4 h4WindGen h4Wind_rel

def h4M0 : Matrix (Fin 4) (Fin 4) (ZMod 11) := !![10, 7, 0, 0; 0, 2, 0, 0; 0, 0, 2, 0; 0, 0, 0, 2]
def h4M1 : Matrix (Fin 4) (Fin 4) (ZMod 11) := !![2, 0, 0, 0; 1, 10, 2, 0; 0, 0, 2, 0; 0, 0, 0, 2]
def h4M2 : Matrix (Fin 4) (Fin 4) (ZMod 11) := !![2, 0, 0, 0; 0, 2, 0, 0; 0, 1, 10, 2; 0, 0, 0, 2]
def h4M3 : Matrix (Fin 4) (Fin 4) (ZMod 11) := !![2, 0, 0, 0; 0, 2, 0, 0; 0, 0, 2, 0; 0, 0, 1, 10]
def h4M0i : Matrix (Fin 4) (Fin 4) (ZMod 11) := !![10, 9, 0, 0; 0, 6, 0, 0; 0, 0, 6, 0; 0, 0, 0, 6]
def h4M1i : Matrix (Fin 4) (Fin 4) (ZMod 11) := !![6, 0, 0, 0; 6, 10, 1, 0; 0, 0, 6, 0; 0, 0, 0, 6]
def h4M2i : Matrix (Fin 4) (Fin 4) (ZMod 11) := !![6, 0, 0, 0; 0, 6, 0, 0; 0, 6, 10, 1; 0, 0, 0, 6]
def h4M3i : Matrix (Fin 4) (Fin 4) (ZMod 11) := !![6, 0, 0, 0; 0, 6, 0, 0; 0, 0, 6, 0; 0, 0, 6, 10]

private lemma h4M0_vi : h4M0 * h4M0i = 1 := by decide
private lemma h4M0_iv : h4M0i * h4M0 = 1 := by decide
private lemma h4M1_vi : h4M1 * h4M1i = 1 := by decide
private lemma h4M1_iv : h4M1i * h4M1 = 1 := by decide
private lemma h4M2_vi : h4M2 * h4M2i = 1 := by decide
private lemma h4M2_iv : h4M2i * h4M2 = 1 := by decide
private lemma h4M3_vi : h4M3 * h4M3i = 1 := by decide
private lemma h4M3_iv : h4M3i * h4M3 = 1 := by decide

def h4HeckeGen : Fin 4 → (Matrix (Fin 4) (Fin 4) (ZMod 11))ˣ
  | ⟨0, _⟩ => ⟨h4M0, h4M0i, h4M0_vi, h4M0_iv⟩
  | ⟨1, _⟩ => ⟨h4M1, h4M1i, h4M1_vi, h4M1_iv⟩
  | ⟨2, _⟩ => ⟨h4M2, h4M2i, h4M2_vi, h4M2_iv⟩
  | ⟨3, _⟩ => ⟨h4M3, h4M3i, h4M3_vi, h4M3_iv⟩

private lemma h4Hecke_rel (i j : Fin 4) (hij : i ≠ j) :
    altWordG (h4HeckeGen i) (h4HeckeGen j) (coxeterH4 i j) =
      altWordG (h4HeckeGen j) (h4HeckeGen i) (coxeterH4 i j) := by
  fin_cases i <;> fin_cases j
  all_goals first | exact absurd rfl hij | (apply Units.ext; decide)

def h4HeckeHom : ArtinGroup coxeterH4 →* (Matrix (Fin 4) (Fin 4) (ZMod 11))ˣ :=
  artinHom coxeterH4 h4HeckeGen h4Hecke_rel

private lemma h4_wind_evals :
    let a : Fin 4 → ArtinGroup coxeterH4 := PresentedGroup.of
    let A01 := a 1 * a 1
    let A23 := a 3 * a 3
    let z012 := (a 1 * a 2) ^ 3
    let D4sq := (a 1 * a 2 * a 3) ^ 4
    (h4WindHom A01).perm = 1 ∧ (h4WindHom A23).perm = 1 ∧
    (h4WindHom z012).perm = 1 ∧ (h4WindHom D4sq).perm = 1 ∧
    (h4WindHom A01).vec 1 = 2 ∧ (h4WindHom A01).vec 2 = 0 ∧ (h4WindHom A01).vec 3 = 0 ∧
    (h4WindHom A23).vec 3 = 2 ∧ (h4WindHom A23).vec 2 = 0 ∧
    (h4WindHom z012).vec 2 = 2 ∧ (h4WindHom z012).vec 3 = 0 ∧
    (h4WindHom D4sq).vec 2 = 2 ∧ (h4WindHom D4sq).vec 3 = 2 := by
  intro a A01 A23 z012 D4sq
  have ha : ∀ i, h4WindHom (a i) = h4WindGen i := artinHom_of _ _ _
  simp only [A01, A23, z012, D4sq, map_mul, map_pow, ha]
  refine ⟨Equiv.ext (by decide), Equiv.ext (by decide), Equiv.ext (by decide),
    Equiv.ext (by decide), by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private lemma h4_hecke_evals :
    let a : Fin 4 → ArtinGroup coxeterH4 := PresentedGroup.of
    let A01 := a 1 * a 1
    let A12 := a 2 * a 2
    let A23 := a 3 * a 3
    let z012 := (a 1 * a 2) ^ 3
    w3 (h4HeckeHom z012) (h4HeckeHom A23) ≠ 1 ∧
    w3 (h4HeckeHom A01) (h4HeckeHom A12) ≠ 1 ∧
    h4HeckeHom A01 * h4HeckeHom A12 ≠ h4HeckeHom A12 * h4HeckeHom A01 := by
  intro a A01 A12 A23 z012
  have ha : ∀ i, h4HeckeHom (a i) = h4HeckeGen i := artinHom_of _ _ _
  simp only [A01, A12, A23, z012, map_mul, map_pow, ha]
  refine ⟨?_, ?_, ?_⟩
  · intro h; exact absurd (congrArg Units.val h) (by decide)
  · intro h; exact absurd (congrArg Units.val h) (by decide)
  · intro h; exact absurd (congrArg Units.val h) (by decide)

/-! ### Section 12: Type `A_{n-1}` (`B_n`) winding + Burau and Type `D_n` (`n ≥ 4`) folding -/

/-- Coxeter matrix of type `A_{n-1}` on `Fin (n - 1)` (`n`-strand braid group `B_n`). -/
def coxeterA (n : ℕ) (i j : Fin (n - 1)) : ℕ :=
  if i = j then 1
  else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 3
  else 2

/-- Folding homomorphism `BD_n →* B_n` (`a_k ↦ b_k` for `k < n-1`, `a_{n-1} ↦ b_{n-2}`). -/
def foldDIdx (n : ℕ) (hn : 4 ≤ n) (i : Fin n) : Fin (n - 1) :=
  if h : i.val + 1 < n then ⟨i.val, by omega⟩ else ⟨n - 2, by omega⟩

private lemma foldD_rel (n : ℕ) (hn : 4 ≤ n) (i j : Fin n) (hij : i ≠ j) :
    altWordG (PresentedGroup.of (rels := artinRels (coxeterA n)) (foldDIdx n hn i))
      (PresentedGroup.of (foldDIdx n hn j)) (coxeterD n i j) =
    altWordG (PresentedGroup.of (foldDIdx n hn j))
      (PresentedGroup.of (foldDIdx n hn i)) (coxeterD n i j) := by
  by_cases hsame : foldDIdx n hn i = foldDIdx n hn j
  · rw [hsame]
  · have hm : coxeterD n i j = coxeterA n (foldDIdx n hn i) (foldDIdx n hn j) := by
      have hfi : (foldDIdx n hn i).val = if i.val + 1 < n then i.val else n - 2 := by
        unfold foldDIdx; split_ifs <;> rfl
      have hfj : (foldDIdx n hn j).val = if j.val + 1 < n then j.val else n - 2 := by
        unfold foldDIdx; split_ifs <;> rfl
      unfold coxeterD coxeterA
      simp only [if_neg hij, if_neg hsame, hfi, hfj]
      by_cases hi : i.val + 1 < n <;> by_cases hj : j.val + 1 < n
      · simp only [if_pos hi, if_pos hj]; split_ifs <;> first | rfl | omega
      · simp only [if_pos hi, if_neg hj]; split_ifs <;> first | rfl | omega
      · simp only [if_neg hi, if_pos hj]; split_ifs <;> first | rfl | omega
      · exfalso; apply hsame; unfold foldDIdx; simp [hi, hj]
    rw [hm]
    exact artin_rel_eq (m := coxeterA n) hsame

def foldD (n : ℕ) (hn : 4 ≤ n) : ArtinGroup (coxeterD n) →* ArtinGroup (coxeterA n) :=
  artinHom (coxeterD n) (fun i => PresentedGroup.of (foldDIdx n hn i)) (foldD_rel n hn)

/-- Alternative folding `BD_4 →* B_4` sending `(a2, a1, a3) ↦ (b0, b1, b2)` and `a0 ↦ b0`. -/
def foldD4AltIdx : Fin 4 → Fin 3
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 2

private lemma foldD4Alt_rel (i j : Fin 4) (hij : i ≠ j) :
    altWordG (PresentedGroup.of (rels := artinRels (coxeterA 4)) (foldD4AltIdx i))
      (PresentedGroup.of (foldD4AltIdx j)) (coxeterD 4 i j) =
    altWordG (PresentedGroup.of (foldD4AltIdx j))
      (PresentedGroup.of (foldD4AltIdx i)) (coxeterD 4 i j) := by
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | rfl
    | exact artin_rel_eq (m := coxeterA 4) (by decide)

def foldD4Alt : ArtinGroup (coxeterD 4) →* ArtinGroup (coxeterA 4) :=
  artinHom (coxeterD 4) (fun i => PresentedGroup.of (foldD4AltIdx i)) foldD4Alt_rel

/-- Induced permutation on `Sym2 α`. -/
def sym2Perm {α : Type*} (p : Equiv.Perm α) : Equiv.Perm (Sym2 α) where
  toFun := Sym2.map p
  invFun := Sym2.map p.symm
  left_inv e := by
    induction e using Sym2.ind with
    | _ x y => simp [Sym2.map_mk]
  right_inv e := by
    induction e using Sym2.ind with
    | _ x y => simp [Sym2.map_mk]

/-- Winding-number homomorphism `B_n →* Wind (Sym2 (Fin n))`. -/
def sym2SwapPerm {n : ℕ} (k : Fin (n - 1)) : Equiv.Perm (Sym2 (Fin n)) :=
  sym2Perm (Equiv.swap (⟨k.val, by omega⟩ : Fin n) ⟨k.val + 1, by omega⟩)

def aWindGen (n : ℕ) (k : Fin (n - 1)) : Wind (Sym2 (Fin n)) :=
  windGen s((⟨k.val, by omega⟩ : Fin n), ⟨k.val + 1, by omega⟩) (sym2SwapPerm k)

private lemma sym2Swap_comm {n : ℕ} {i j : Fin (n - 1)}
    (h1 : i.val + 1 ≠ j.val) (h2 : j.val + 1 ≠ i.val) (hij : i ≠ j) :
    let swi := Equiv.swap (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩
    let swj := Equiv.swap (⟨j.val, by omega⟩ : Fin n) ⟨j.val + 1, by omega⟩
    ∀ x : Fin n, swi (swj x) = swj (swi x) := by
  intro swi swj x
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hdisj1 : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨j.val, by omega⟩ := by
    intro h; apply hne; simpa using h
  have hdisj2 : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨j.val + 1, by omega⟩ := by
    intro h; apply h2; exact (Fin.mk.inj h).symm
  have hdisj3 : (⟨i.val + 1, by omega⟩ : Fin n) ≠ ⟨j.val, by omega⟩ := by
    intro h; apply h1; exact Fin.mk.inj h
  have hdisj4 : (⟨i.val + 1, by omega⟩ : Fin n) ≠ ⟨j.val + 1, by omega⟩ := by
    intro h; apply hne; have := Fin.mk.inj h; omega
  by_cases hx1 : x = ⟨i.val, by omega⟩
  · subst hx1; simp [swi, swj, Equiv.swap_apply_of_ne_of_ne, hdisj1, hdisj2, hdisj3, hdisj4]
  · by_cases hx2 : x = ⟨i.val + 1, by omega⟩
    · subst hx2; simp [swi, swj, Equiv.swap_apply_of_ne_of_ne, hdisj1, hdisj2, hdisj3, hdisj4]
    · by_cases hx3 : x = ⟨j.val, by omega⟩
      · subst hx3
        simp [swi, swj, Equiv.swap_apply_of_ne_of_ne, hdisj1.symm, hdisj2.symm, hdisj3.symm,
          hdisj4.symm]
      · by_cases hx4 : x = ⟨j.val + 1, by omega⟩
        · subst hx4
          simp [swi, swj, Equiv.swap_apply_of_ne_of_ne, hdisj1.symm, hdisj2.symm, hdisj3.symm,
            hdisj4.symm]
        · simp [swi, swj, Equiv.swap_apply_of_ne_of_ne, hx1, hx2, hx3, hx4]

private lemma aWind_rel3 {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    aWindGen n i * aWindGen n j * aWindGen n i = aWindGen n j * aWindGen n i * aWindGen n j := by
  let a : Fin n := ⟨i.val, by omega⟩
  let b : Fin n := ⟨i.val + 1, by omega⟩
  let c : Fin n := ⟨i.val + 2, by omega⟩
  have hab : a ≠ b := by intro heq; have := Fin.mk.inj heq; omega
  have hbc : b ≠ c := by intro heq; have := Fin.mk.inj heq; omega
  have hac : a ≠ c := by intro heq; have := Fin.mk.inj heq; omega
  have hj1 : (⟨j.val, by omega⟩ : Fin n) = b := Fin.ext h.symm
  have hj2 : (⟨j.val + 1, by omega⟩ : Fin n) = c := Fin.ext (by dsimp [c]; omega)
  have hsw_eq : ∀ x : Fin n,
      (Equiv.swap a b) ((Equiv.swap b c) ((Equiv.swap a b) x)) =
      (Equiv.swap b c) ((Equiv.swap a b) ((Equiv.swap b c) x)) := by
    intro x
    by_cases hxa : x = a
    · subst hxa; simp [Equiv.swap_apply_of_ne_of_ne, hab, hbc, hac, hab.symm, hbc.symm, hac.symm]
    · by_cases hxb : x = b
      · subst hxb; simp [Equiv.swap_apply_of_ne_of_ne, hab, hbc, hac, hab.symm, hbc.symm, hac.symm]
      · by_cases hxc : x = c
        · subst hxc
          simp [Equiv.swap_apply_of_ne_of_ne, hab, hbc, hac, hab.symm, hbc.symm, hac.symm]
        · simp [Equiv.swap_apply_of_ne_of_ne, hxa, hxb, hxc]
  apply Wind.ext
  · intro e
    change ((aWindGen n i).vec e + (aWindGen n j).vec ((sym2SwapPerm i).symm e)) +
        (aWindGen n i).vec ((sym2SwapPerm i * sym2SwapPerm j).symm e) =
      ((aWindGen n j).vec e + (aWindGen n i).vec ((sym2SwapPerm j).symm e)) +
        (aWindGen n j).vec ((sym2SwapPerm j * sym2SwapPerm i).symm e)
    have hsi : (sym2SwapPerm i).symm = sym2Perm (Equiv.swap a b) := by
      apply Equiv.ext; intro z
      change Sym2.map (Equiv.swap a b).symm z = Sym2.map (Equiv.swap a b) z
      rw [Equiv.symm_swap]
    have hsj : (sym2SwapPerm j).symm = sym2Perm (Equiv.swap b c) := by
      apply Equiv.ext; intro z
      change Sym2.map (Equiv.swap _ _).symm z = Sym2.map (Equiv.swap b c) z
      rw [hj1, hj2, Equiv.symm_swap]
    have hsij : (sym2SwapPerm i * sym2SwapPerm j).symm e =
        Sym2.map (Equiv.swap b c) (Sym2.map (Equiv.swap a b) e) := by
      change Sym2.map (Equiv.swap _ _).symm (Sym2.map (Equiv.swap a b).symm e) = _
      rw [hj1, hj2, Equiv.symm_swap, Equiv.symm_swap]
    have hsji : (sym2SwapPerm j * sym2SwapPerm i).symm e =
        Sym2.map (Equiv.swap a b) (Sym2.map (Equiv.swap b c) e) := by
      change Sym2.map (Equiv.swap a b).symm (Sym2.map (Equiv.swap _ _).symm e) = _
      rw [hj1, hj2, Equiv.symm_swap, Equiv.symm_swap]
    simp only [aWindGen, windGen, hj1, hj2, hsi, hsj, hsij, hsji]
    change (if e = s(a, b) then (1 : ℤ) else 0) +
        (if Sym2.map (Equiv.swap a b) e = s(b, c) then 1 else 0) +
        (if Sym2.map (Equiv.swap b c) (Sym2.map (Equiv.swap a b) e) = s(a, b) then 1 else 0) =
      (if e = s(b, c) then 1 else 0) +
        (if Sym2.map (Equiv.swap b c) e = s(a, b) then 1 else 0) +
        (if Sym2.map (Equiv.swap a b) (Sym2.map (Equiv.swap b c) e) = s(b, c) then 1 else 0)
    -- Rewrite the Sym2 equalities using involutivity of `Sym2.map (Equiv.swap _ _)`!
    have hm1 : Sym2.map (Equiv.swap a b) e = s(b, c) ↔ e = s(a, c) := by
      constructor <;> intro he
      · have := congrArg (Sym2.map (Equiv.swap a b)) he
        simpa [Sym2.map_map, Equiv.swap_apply_of_ne_of_ne, hab, hbc, hac, hab.symm, hbc.symm,
          hac.symm] using this
      · rw [he]
        simp [Sym2.map_mk, Equiv.swap_apply_of_ne_of_ne, hab, hbc, hac, hab.symm, hbc.symm,
          hac.symm]
    have hm2 : Sym2.map (Equiv.swap b c) (Sym2.map (Equiv.swap a b) e) = s(a, b) ↔ e = s(b, c) := by
      constructor <;> intro he
      · have h' := congrArg (Sym2.map (Equiv.swap a b) ∘ Sym2.map (Equiv.swap b c)) he
        simpa [Sym2.map_map, Equiv.swap_apply_of_ne_of_ne, hab, hbc, hac, hab.symm, hbc.symm,
          hac.symm, Sym2.eq_swap] using h'
      · rw [he]
        simp [Sym2.map_mk, Equiv.swap_apply_of_ne_of_ne, hab, hbc, hac, hab.symm, hbc.symm,
          hac.symm, Sym2.eq_swap]
    have hm3 : Sym2.map (Equiv.swap b c) e = s(a, b) ↔ e = s(a, c) := by
      constructor <;> intro he
      · have := congrArg (Sym2.map (Equiv.swap b c)) he
        simpa [Sym2.map_map, Equiv.swap_apply_of_ne_of_ne, hab, hbc, hac, hab.symm, hbc.symm,
          hac.symm] using this
      · rw [he]
        simp [Sym2.map_mk, Equiv.swap_apply_of_ne_of_ne, hab, hbc, hac, hab.symm, hbc.symm,
          hac.symm]
    have hm4 : Sym2.map (Equiv.swap a b) (Sym2.map (Equiv.swap b c) e) = s(b, c) ↔ e = s(a, b) := by
      constructor <;> intro he
      · have h' := congrArg (Sym2.map (Equiv.swap b c) ∘ Sym2.map (Equiv.swap a b)) he
        simpa [Sym2.map_map, Equiv.swap_apply_of_ne_of_ne, hab, hbc, hac, hab.symm, hbc.symm,
          hac.symm, Sym2.eq_swap] using h'
      · rw [he]
        simp [Sym2.map_mk, Equiv.swap_apply_of_ne_of_ne, hab, hbc, hac, hab.symm, hbc.symm,
          hac.symm, Sym2.eq_swap]
    simp only [hm1, hm2, hm3, hm4]
    ring
  · intro e
    change (sym2SwapPerm i * sym2SwapPerm j * sym2SwapPerm i) e =
      (sym2SwapPerm j * sym2SwapPerm i * sym2SwapPerm j) e
    induction e using Sym2.ind with
    | _ x y =>
      change Sym2.map (Equiv.swap a b) (Sym2.map (Equiv.swap ⟨j.val, _⟩ ⟨j.val + 1, _⟩)
          (Sym2.map (Equiv.swap a b) s(x, y))) =
        Sym2.map (Equiv.swap ⟨j.val, _⟩ ⟨j.val + 1, _⟩) (Sym2.map (Equiv.swap a b)
          (Sym2.map (Equiv.swap ⟨j.val, _⟩ ⟨j.val + 1, _⟩) s(x, y)))
      rw [hj1, hj2]
      simp only [Sym2.map_mk]
      rw [hsw_eq x, hsw_eq y]

private lemma aWind_rel (n : ℕ) (i j : Fin (n - 1)) (hij : i ≠ j) :
    altWordG (aWindGen n i) (aWindGen n j) (coxeterA n i j) =
      altWordG (aWindGen n j) (aWindGen n i) (coxeterA n i j) := by
  unfold coxeterA
  simp only [if_neg hij]
  split_ifs with h3
  · simp only [altWordG, mul_one, ← mul_assoc]
    rcases h3 with h | h
    · exact aWind_rel3 h
    · exact (aWind_rel3 h).symm
  · simp only [altWordG, mul_one]
    push_neg at h3
    have hsw := sym2Swap_comm (n := n) h3.1 h3.2 hij
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hdisj : ∀ (x : Fin n),
        (x = ⟨j.val, by omega⟩ ∨ x = ⟨j.val + 1, by omega⟩) →
        Equiv.swap (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩ x = x := by
      intro x hx
      rcases hx with rfl | rfl <;>
        exact Equiv.swap_apply_of_ne_of_ne (by intro h; have := Fin.mk.inj h; omega)
          (by intro h; have := Fin.mk.inj h; omega)
    have hdisj' : ∀ (x : Fin n),
        (x = ⟨i.val, by omega⟩ ∨ x = ⟨i.val + 1, by omega⟩) →
        Equiv.swap (⟨j.val, by omega⟩ : Fin n) ⟨j.val + 1, by omega⟩ x = x := by
      intro x hx
      rcases hx with rfl | rfl <;>
        exact Equiv.swap_apply_of_ne_of_ne (by intro h; have := Fin.mk.inj h; omega)
          (by intro h; have := Fin.mk.inj h; omega)
    apply Wind.ext
    · intro e
      change (aWindGen n i).vec e + (aWindGen n j).vec ((sym2SwapPerm i).symm e) =
        (aWindGen n j).vec e + (aWindGen n i).vec ((sym2SwapPerm j).symm e)
      have h1 : (sym2SwapPerm i).symm e = s(⟨j.val, by omega⟩, ⟨j.val + 1, by omega⟩) ↔
          e = s(⟨j.val, by omega⟩, ⟨j.val + 1, by omega⟩) := by
        have hfix : sym2SwapPerm i s((⟨j.val, by omega⟩ : Fin n), ⟨j.val + 1, by omega⟩) =
            s(⟨j.val, by omega⟩, ⟨j.val + 1, by omega⟩) := by
          change Sym2.map _ s((⟨j.val, by omega⟩ : Fin n), ⟨j.val + 1, by omega⟩) = _
          rw [Sym2.map_mk, hdisj _ (Or.inl rfl), hdisj _ (Or.inr rfl)]
        rw [Equiv.symm_apply_eq, hfix]
      have h2 : (sym2SwapPerm j).symm e = s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩) ↔
          e = s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩) := by
        have hfix : sym2SwapPerm j s((⟨i.val, by omega⟩ : Fin n), ⟨i.val + 1, by omega⟩) =
            s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩) := by
          change Sym2.map _ s((⟨i.val, by omega⟩ : Fin n), ⟨i.val + 1, by omega⟩) = _
          rw [Sym2.map_mk, hdisj' _ (Or.inl rfl), hdisj' _ (Or.inr rfl)]
        rw [Equiv.symm_apply_eq, hfix]
      simp only [aWindGen, windGen, h1, h2]
      ring
    · intro e
      change (sym2SwapPerm i * sym2SwapPerm j) e = (sym2SwapPerm j * sym2SwapPerm i) e
      induction e using Sym2.ind with
      | _ x y =>
        change Sym2.map _ (Sym2.map _ s(x, y)) = Sym2.map _ (Sym2.map _ s(x, y))
        simp only [Sym2.map_mk]
        rw [hsw x, hsw y]

def aWindHom (n : ℕ) : ArtinGroup (coxeterA n) →* Wind (Sym2 (Fin n)) :=
  artinHom (coxeterA n) (aWindGen n) (aWind_rel n)

/-- `n × n` Burau matrix over `ZMod 11` at `q = 2` (acts on `{k, k+1}` by `[[0, 2], [1, 10]]`). -/
def burauMat (n : ℕ) (k : Fin (n - 1)) : Matrix (Fin n) (Fin n) (ZMod 11) :=
  Matrix.of fun i j =>
    if i.val = k.val ∧ j.val = k.val then 0
    else if i.val = k.val ∧ j.val = k.val + 1 then 2
    else if i.val = k.val + 1 ∧ j.val = k.val then 1
    else if i.val = k.val + 1 ∧ j.val = k.val + 1 then 10
    else if i = j then 1
    else 0

def burauInv (n : ℕ) (k : Fin (n - 1)) : Matrix (Fin n) (Fin n) (ZMod 11) :=
  Matrix.of fun i j =>
    if i.val = k.val ∧ j.val = k.val then 6
    else if i.val = k.val ∧ j.val = k.val + 1 then 1
    else if i.val = k.val + 1 ∧ j.val = k.val then 6
    else if i.val = k.val + 1 ∧ j.val = k.val + 1 then 0
    else if i = j then 1
    else 0

private lemma burauMat_mul_inv (n : ℕ) (k : Fin (n - 1)) : burauMat n k * burauInv n k = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.one_apply, burauMat, burauInv, Matrix.of_apply]
  let a : Fin n := ⟨k.val, by omega⟩
  let b : Fin n := ⟨k.val + 1, by omega⟩
  have hab : a ≠ b := by intro h; have := Fin.mk.inj h; omega
  by_cases hi : i = a
  · subst hi
    rw [Finset.sum_eq_add a b hab (by
      rintro x _ ⟨hxa, hxb⟩
      have h1 : x.val ≠ k.val := fun hv => hxa (Fin.ext hv)
      have h2 : x.val ≠ k.val + 1 := fun hv => hxb (Fin.ext hv)
      simp [a, h1, h2, Ne.symm hxa]) (fun h => absurd (Finset.mem_univ a) h)
      (fun h => absurd (Finset.mem_univ b) h)]
    by_cases hj1 : j = a
    · subst hj1; simp [a, b, hab]; decide
    · by_cases hj2 : j = b
      · subst hj2; simp [a, b, hab, hab.symm]
      · have h1 : j.val ≠ k.val := fun hv => hj1 (Fin.ext hv)
        have h2 : j.val ≠ k.val + 1 := fun hv => hj2 (Fin.ext hv)
        simp [a, b, hab, hj1, hj2, Ne.symm hj1, Ne.symm hj2, h1, h2]
  · by_cases hi2 : i = b
    · subst hi2
      rw [Finset.sum_eq_add a b hab (by
        rintro x _ ⟨hxa, hxb⟩
        have h1 : x.val ≠ k.val := fun hv => hxa (Fin.ext hv)
        have h2 : x.val ≠ k.val + 1 := fun hv => hxb (Fin.ext hv)
        simp [b, h1, h2, Ne.symm hxb]) (fun h => absurd (Finset.mem_univ a) h)
        (fun h => absurd (Finset.mem_univ b) h)]
      by_cases hj1 : j = a
      · subst hj1; simp [a, b, hab, hab.symm]; decide
      · by_cases hj2 : j = b
        · subst hj2; simp [a, b, hab, hab.symm]
        · have h1 : j.val ≠ k.val := fun hv => hj1 (Fin.ext hv)
          have h2 : j.val ≠ k.val + 1 := fun hv => hj2 (Fin.ext hv)
          simp [a, b, hab, hj1, hj2, Ne.symm hj1, Ne.symm hj2, h1, h2]
    · have hi1' : i.val ≠ k.val := fun hv => hi (Fin.ext hv)
      have hi2' : i.val ≠ k.val + 1 := fun hv => hi2 (Fin.ext hv)
      rw [Finset.sum_eq_single i (by
        intro x _ hxi
        simp [hi1', hi2', hxi.symm]) (by simp)]
      simp [hi1', hi2']

private lemma burauInv_mul_mat (n : ℕ) (k : Fin (n - 1)) : burauInv n k * burauMat n k = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.one_apply, burauMat, burauInv, Matrix.of_apply]
  let a : Fin n := ⟨k.val, by omega⟩
  let b : Fin n := ⟨k.val + 1, by omega⟩
  have hab : a ≠ b := by intro h; have := Fin.mk.inj h; omega
  by_cases hi : i = a
  · subst hi
    rw [Finset.sum_eq_add a b hab (by
      rintro x _ ⟨hxa, hxb⟩
      have h1 : x.val ≠ k.val := fun hv => hxa (Fin.ext hv)
      have h2 : x.val ≠ k.val + 1 := fun hv => hxb (Fin.ext hv)
      simp [a, h1, h2, Ne.symm hxa]) (fun h => absurd (Finset.mem_univ a) h)
      (fun h => absurd (Finset.mem_univ b) h)]
    by_cases hj1 : j = a
    · subst hj1; simp [a, b, hab]
    · by_cases hj2 : j = b
      · subst hj2; simp [a, b, hab, hab.symm]; decide
      · have h1 : j.val ≠ k.val := fun hv => hj1 (Fin.ext hv)
        have h2 : j.val ≠ k.val + 1 := fun hv => hj2 (Fin.ext hv)
        simp [a, b, hab, hj1, hj2, Ne.symm hj1, Ne.symm hj2, h1, h2]
  · by_cases hi2 : i = b
    · subst hi2
      rw [Finset.sum_eq_add a b hab (by
        rintro x _ ⟨hxa, hxb⟩
        have h1 : x.val ≠ k.val := fun hv => hxa (Fin.ext hv)
        have h2 : x.val ≠ k.val + 1 := fun hv => hxb (Fin.ext hv)
        simp [b, h1, h2, Ne.symm hxb]) (fun h => absurd (Finset.mem_univ a) h)
        (fun h => absurd (Finset.mem_univ b) h)]
      by_cases hj1 : j = a
      · subst hj1; simp [a, b, hab, hab.symm]
      · by_cases hj2 : j = b
        · subst hj2; simp [a, b, hab, hab.symm]; decide
        · have h1 : j.val ≠ k.val := fun hv => hj1 (Fin.ext hv)
          have h2 : j.val ≠ k.val + 1 := fun hv => hj2 (Fin.ext hv)
          simp [a, b, hab, hj1, hj2, Ne.symm hj1, Ne.symm hj2, h1, h2]
    · have hi1' : i.val ≠ k.val := fun hv => hi (Fin.ext hv)
      have hi2' : i.val ≠ k.val + 1 := fun hv => hi2 (Fin.ext hv)
      rw [Finset.sum_eq_single i (by
        intro x _ hxi
        simp [hi1', hi2', hxi.symm]) (by simp)]
      simp [hi1', hi2']

def burauUnit (n : ℕ) (k : Fin (n - 1)) : (Matrix (Fin n) (Fin n) (ZMod 11))ˣ :=
  ⟨burauMat n k, burauInv n k, burauMat_mul_inv n k, burauInv_mul_mat n k⟩

/-- Restricting block-diagonal matrices on a contiguous `m`-block `{k, ..., k+m-1}` is a ring
action; we prove the braid relation for `burauMat` cleanly via its action on basis vectors! -/
private lemma burauMat_mulVec (n : ℕ) (k : Fin (n - 1)) (v : Fin n → ZMod 11) (i : Fin n) :
    (burauMat n k).mulVec v i =
      if i.val = k.val then 2 * v ⟨k.val + 1, by omega⟩
      else if i.val = k.val + 1 then v ⟨k.val, by omega⟩ + 10 * v ⟨k.val + 1, by omega⟩
      else v i := by
  simp only [Matrix.mulVec, dotProduct, burauMat, Matrix.of_apply]
  let a : Fin n := ⟨k.val, by omega⟩
  let b : Fin n := ⟨k.val + 1, by omega⟩
  have hab : a ≠ b := by intro h; have := Fin.mk.inj h; omega
  by_cases hi1 : i.val = k.val
  · simp only [if_pos hi1]
    rw [Finset.sum_eq_single b (by
      intro x _ hxb
      have hx2 : x.val ≠ k.val + 1 := fun hv => hxb (Fin.ext hv)
      by_cases hx1 : x.val = k.val
      · simp [hi1, hx1, hx2]
      · have hxi : i ≠ x := fun heq => hx1 (heq ▸ hi1)
        simp [hi1, hx1, hx2, hxi]) (by simp)]
    simp [b, hi1]
  · by_cases hi2 : i.val = k.val + 1
    · simp only [if_neg hi1, if_pos hi2]
      rw [Finset.sum_eq_add a b hab (by
        rintro x _ ⟨hxa, hxb⟩
        have hx1 : x.val ≠ k.val := fun hv => hxa (Fin.ext hv)
        have hx2 : x.val ≠ k.val + 1 := fun hv => hxb (Fin.ext hv)
        have hxi : i ≠ x := fun heq => hx2 (heq ▸ hi2)
        simp [hi1, hi2, hx1, hx2, hxi]) (fun h => absurd (Finset.mem_univ a) h)
        (fun h => absurd (Finset.mem_univ b) h)]
      simp [a, b, hi1, hi2]
    · simp only [if_neg hi1, if_neg hi2]
      rw [Finset.sum_eq_single i (by
        intro x _ hxi
        simp [hi1, hi2, hxi.symm]) (by simp)]
      simp [hi1, hi2]

private lemma burau_rel (n : ℕ) (i j : Fin (n - 1)) (hij : i ≠ j) :
    altWordG (burauUnit n i) (burauUnit n j) (coxeterA n i j) =
      altWordG (burauUnit n j) (burauUnit n i) (coxeterA n i j) := by
  apply Units.ext
  unfold coxeterA
  simp only [if_neg hij]
  split_ifs with h3
  · suffices hstep : ∀ (r s : Fin (n - 1)), r.val + 1 = s.val →
        burauMat n r * burauMat n s * burauMat n r =
          burauMat n s * burauMat n r * burauMat n s by
      simp only [altWordG, Units.val_mul, Units.val_one, mul_one, ← mul_assoc, burauUnit]
      rcases h3 with h | h
      · exact hstep i j h
      · exact (hstep j i h).symm
    intro r s hrs
    apply Matrix.ext_of_mulVec_single
    intro c
    ext x
    simp only [← Matrix.mulVec_mulVec, burauMat_mulVec]
    have h1 : (⟨r.val + 1, by omega⟩ : Fin n) = ⟨s.val, by omega⟩ := Fin.ext hrs
    have hr0s0 : r.val ≠ s.val := by omega
    have hr0s1 : r.val ≠ s.val + 1 := by omega
    have hs0r0 : s.val ≠ r.val := by omega
    have hs1r0 : s.val + 1 ≠ r.val := by omega
    have hs1r1 : s.val + 1 ≠ r.val + 1 := by omega
    have hs1s0 : s.val + 1 ≠ s.val := by omega
    have hr1r0 : r.val + 1 ≠ r.val := by omega
    by_cases hx0 : x.val = r.val
    · have hs0 : x.val ≠ s.val := by omega
      have hs1 : x.val ≠ s.val + 1 := by omega
      have hr1 : x.val ≠ r.val + 1 := by omega
      simp only [hx0, hr1, hs0, hs1, hr0s0, hr0s1, hs0r0, hs1r0, hs1r1, hs1s0, hr1r0, hrs, h1,
        ↓reduceIte]
    · by_cases hx1 : x.val = r.val + 1
      · have hs0 : x.val = s.val := by omega
        have hs1 : x.val ≠ s.val + 1 := by omega
        simp only [hx0, hx1, hs0, hs1, hr0s0, hr0s1, hs0r0, hs1r0, hs1r1, hs1s0, hr1r0, hrs, h1,
          ↓reduceIte]
        ring
      · by_cases hx2 : x.val = r.val + 2
        · have hs0 : x.val ≠ s.val := by omega
          have hs1 : x.val = s.val + 1 := by omega
          simp only [hx0, hx1, hs0, hs1, hr0s0, hr0s1, hs0r0, hs1r0, hs1r1, hs1s0, hr1r0, hrs, h1,
            ↓reduceIte]
          ring_nf
          rw [show (120 : ZMod 11) = 10 from by decide]
        · have hs0 : x.val ≠ s.val := by omega
          have hs1 : x.val ≠ s.val + 1 := by omega
          simp only [hx0, hx1, hs0, hs1, ↓reduceIte]
  · simp only [altWordG, Units.val_mul, mul_one, burauUnit]
    push Not at h3
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hne11 : i.val + 1 ≠ j.val + 1 := by omega
    apply Matrix.ext_of_mulVec_single
    intro c
    ext x
    simp only [← Matrix.mulVec_mulVec, burauMat_mulVec]
    by_cases hxi0 : x.val = i.val
    · have hxj0 : x.val ≠ j.val := by omega
      have hxj1 : x.val ≠ j.val + 1 := by omega
      simp only [hxi0, hxj0, hxj1, hne, h3.1, h3.2, hne.symm, h3.1.symm, h3.2.symm, hne11,
        hne11.symm, ↓reduceIte]
    · by_cases hxi1 : x.val = i.val + 1
      · have hxj0 : x.val ≠ j.val := by omega
        have hxj1 : x.val ≠ j.val + 1 := by omega
        simp only [hxi0, hxi1, hxj0, hxj1, hne, h3.1, h3.2, hne.symm, h3.1.symm, h3.2.symm, hne11,
          hne11.symm, ↓reduceIte]
      · by_cases hxj0 : x.val = j.val
        · simp only [hxi0, hxi1, hxj0, hne, h3.1, h3.2, hne.symm, h3.1.symm, h3.2.symm, hne11,
            hne11.symm, ↓reduceIte]
        · by_cases hxj1 : x.val = j.val + 1
          · simp only [hxi0, hxi1, hxj0, hxj1, hne, h3.1, h3.2, hne.symm, h3.1.symm, h3.2.symm,
              hne11, hne11.symm, ↓reduceIte]
          · simp only [hxi0, hxi1, hxj0, hxj1, ↓reduceIte]

def aBurauHom (n : ℕ) : ArtinGroup (coxeterA n) →* (Matrix (Fin n) (Fin n) (ZMod 11))ˣ :=
  artinHom (coxeterA n) (burauUnit n) (burau_rel n)

/-- Block-diagonal subalgebra on `{k, k+1, k+2, k+3} ⊆ Fin n`, sending `burauUnit n (k+r)` to
`burauUnit 4 r`! -/
def IsBlock4 (n k : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 11)) : Prop :=
  ∀ i j : Fin n, ((k ≤ i.val ∧ i.val < k + 4) ↔ ¬ (k ≤ j.val ∧ j.val < k + 4)) → M i j = 0

def sub4 (n k : ℕ) (hk : k + 3 < n) (M : Matrix (Fin n) (Fin n) (ZMod 11)) :
    Matrix (Fin 4) (Fin 4) (ZMod 11) :=
  Matrix.of fun a b => M ⟨k + a.val, by omega⟩ ⟨k + b.val, by omega⟩

private lemma isBlock4_mul {n k : ℕ} {A B : Matrix (Fin n) (Fin n) (ZMod 11)}
    (hA : IsBlock4 n k A) (hB : IsBlock4 n k B) : IsBlock4 n k (A * B) := by
  intro i j hij
  simp only [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : k ≤ x.val ∧ x.val < k + 4
  · by_cases hi : k ≤ i.val ∧ i.val < k + 4
    · have hj : ¬ (k ≤ j.val ∧ j.val < k + 4) := hij.mp hi
      rw [hB x j (by tauto), mul_zero]
    · rw [hA i x (by tauto), zero_mul]
  · by_cases hi : k ≤ i.val ∧ i.val < k + 4
    · rw [hA i x (by tauto), zero_mul]
    · rw [hB x j (by tauto), mul_zero]

private lemma sub4_mul {n k : ℕ} (hk : k + 3 < n) {A B : Matrix (Fin n) (Fin n) (ZMod 11)}
    (hA : IsBlock4 n k A) :
    sub4 n k hk (A * B) = sub4 n k hk A * sub4 n k hk B := by
  ext a b
  simp only [sub4, Matrix.mul_apply, Matrix.of_apply]
  symm
  let emb : Fin 4 ↪ Fin n := ⟨fun r => ⟨k + r.val, by omega⟩, fun r s h => by
    apply Fin.ext; have := Fin.mk.inj h; omega⟩
  change ∑ x : Fin 4, A (emb a) (emb x) * B (emb x) (emb b) =
    ∑ y : Fin n, A (emb a) y * B y (emb b)
  have hsum : ∑ x : Fin 4, A (emb a) (emb x) * B (emb x) (emb b) =
      ∑ y ∈ Finset.univ.map emb, A (emb a) y * B y (emb b) := by
    rw [Finset.sum_map]
  rw [hsum]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro y _ hynot
  have hemb_val : ∀ r : Fin 4, (emb r).val = k + r.val := fun _ => rfl
  have hny : ¬ (k ≤ y.val ∧ y.val < k + 4) := by
    rintro ⟨hy1, hy2⟩
    apply hynot
    rw [Finset.mem_map]
    exact ⟨⟨y.val - k, by omega⟩, Finset.mem_univ _,
      Fin.ext (by rw [hemb_val]; simp only [Fin.val_mk]; omega)⟩
  have ha : k ≤ (emb a).val ∧ (emb a).val < k + 4 := by rw [hemb_val]; omega
  rw [hA (emb a) y ⟨fun _ => hny, fun _ => ha⟩, zero_mul]

private lemma burauMat_isBlock4 {n k : ℕ} (hk : k + 3 < n) (r : Fin 3) :
    IsBlock4 n k (burauMat n ⟨k + r.val, by omega⟩) := by
  intro i j hij
  simp only [burauMat, Matrix.of_apply]
  have hne : i ≠ j := by
    intro h; subst h; exact (hij.mp (by tauto)) (by tauto)
  by_cases hi : k ≤ i.val ∧ i.val < k + 4
  · have hj : ¬ (k ≤ j.val ∧ j.val < k + 4) := hij.mp hi
    have hj1 : j.val ≠ k + r.val := by omega
    have hj2 : j.val ≠ k + r.val + 1 := by omega
    simp [hj1, hj2, hne]
  · have hi1 : i.val ≠ k + r.val := by omega
    have hi2 : i.val ≠ k + r.val + 1 := by omega
    simp [hi1, hi2, hne]

private lemma burauInv_isBlock4 {n k : ℕ} (hk : k + 3 < n) (r : Fin 3) :
    IsBlock4 n k (burauInv n ⟨k + r.val, by omega⟩) := by
  intro i j hij
  simp only [burauInv, Matrix.of_apply]
  have hne : i ≠ j := by
    intro h; subst h; exact (hij.mp (by tauto)) (by tauto)
  by_cases hi : k ≤ i.val ∧ i.val < k + 4
  · have hj : ¬ (k ≤ j.val ∧ j.val < k + 4) := hij.mp hi
    have hj1 : j.val ≠ k + r.val := by omega
    have hj2 : j.val ≠ k + r.val + 1 := by omega
    simp [hj1, hj2, hne]
  · have hi1 : i.val ≠ k + r.val := by omega
    have hi2 : i.val ≠ k + r.val + 1 := by omega
    simp [hi1, hi2, hne]

private lemma sub4_burauMat {n k : ℕ} (hk : k + 3 < n) (r : Fin 3) :
    sub4 n k hk (burauMat n ⟨k + r.val, by omega⟩) = burauMat 4 r := by
  ext a b
  simp only [sub4, burauMat, Matrix.of_apply]
  have h1 : (k + a.val = k + r.val) ↔ (a.val = r.val) := by omega
  have h2 : (k + b.val = k + r.val) ↔ (b.val = r.val) := by omega
  have h3 : (k + b.val = k + r.val + 1) ↔ (b.val = r.val + 1) := by omega
  have h4 : (k + a.val = k + r.val + 1) ↔ (a.val = r.val + 1) := by omega
  have h5 : ((⟨k + a.val, by omega⟩ : Fin n) = ⟨k + b.val, by omega⟩) ↔ (a = b) := by
    constructor
    · intro h; apply Fin.ext; have := Fin.mk.inj h; omega
    · rintro rfl; rfl
  simp only [h1, h2, h3, h4, h5]

private lemma sub4_burauInv {n k : ℕ} (hk : k + 3 < n) (r : Fin 3) :
    sub4 n k hk (burauInv n ⟨k + r.val, by omega⟩) = burauInv 4 r := by
  ext a b
  simp only [sub4, burauInv, Matrix.of_apply]
  have h1 : (k + a.val = k + r.val) ↔ (a.val = r.val) := by omega
  have h2 : (k + b.val = k + r.val) ↔ (b.val = r.val) := by omega
  have h3 : (k + b.val = k + r.val + 1) ↔ (b.val = r.val + 1) := by omega
  have h4 : (k + a.val = k + r.val + 1) ↔ (a.val = r.val + 1) := by omega
  have h5 : ((⟨k + a.val, by omega⟩ : Fin n) = ⟨k + b.val, by omega⟩) ↔ (a = b) := by
    constructor
    · intro h; apply Fin.ext; have := Fin.mk.inj h; omega
    · rintro rfl; rfl
  simp only [h1, h2, h3, h4, h5]

/-- Subgroup of `(Matrix (Fin n) (Fin n) (ZMod 11))ˣ` consisting of block-diagonal units on
`{k, k+1, k+2, k+3}`, with a homomorphism `sub4Hom` to `(Matrix (Fin 4) (Fin 4) (ZMod 11))ˣ`. -/
def block4Subgroup (n k : ℕ) : Subgroup (Matrix (Fin n) (Fin n) (ZMod 11))ˣ where
  carrier := { u | IsBlock4 n k u.val ∧ IsBlock4 n k u.inv }
  one_mem' := ⟨fun i j hij => by
      simp only [Units.val_one, Matrix.one_apply]
      have hne : i ≠ j := fun h => by subst h; exact (hij.mp (by tauto)) (by tauto)
      simp [hne],
    fun i j hij => by
      simp only [Units.inv_eq_val_inv, inv_one, Units.val_one, Matrix.one_apply]
      have hne : i ≠ j := fun h => by subst h; exact (hij.mp (by tauto)) (by tauto)
      simp [hne]⟩
  mul_mem' := fun {a b} ha hb => ⟨isBlock4_mul ha.1 hb.1, isBlock4_mul hb.2 ha.2⟩
  inv_mem' := fun {a} ha => ⟨ha.2, ha.1⟩

def sub4UnitHom (n k : ℕ) (hk : k + 3 < n) :
    ↥(block4Subgroup n k) →* (Matrix (Fin 4) (Fin 4) (ZMod 11))ˣ where
  toFun u := ⟨sub4 n k hk u.1.val, sub4 n k hk u.1.inv,
    by
      rw [← sub4_mul hk u.2.1, u.1.val_inv]
      ext a b; simp [sub4, Matrix.one_apply, Fin.ext_iff],
    by
      rw [← sub4_mul hk u.2.2, u.1.inv_val]
      ext a b; simp [sub4, Matrix.one_apply, Fin.ext_iff]⟩
  map_one' := by
    apply Units.ext; ext a b; simp [sub4, Matrix.one_apply, Fin.ext_iff]
  map_mul' u v := by
    apply Units.ext; exact sub4_mul hk u.2.1

private lemma burau4_evals :
    let u0 := burauUnit 4 0
    let u1 := burauUnit 4 1
    let u2 := burauUnit 4 2
    let A01 := u0 * u0
    let A12 := u1 * u1
    let A23 := u2 * u2
    let z012 := (u0 * u1) ^ 3
    w3 z012 A23 ≠ 1 ∧ w3 A01 A12 ≠ 1 ∧ A01 * A12 ≠ A12 * A01 := by
  intro u0 u1 u2 A01 A12 A23 z012
  refine ⟨?_, ?_, ?_⟩
  · intro h; exact absurd (congrArg Units.val h) (by decide)
  · intro h; exact absurd (congrArg Units.val h) (by decide)
  · intro h; exact absurd (congrArg Units.val h) (by decide)

private lemma a_triple_burau_evals (n k : ℕ) (hk : k + 3 < n) :
    let b : Fin (n - 1) → ArtinGroup (coxeterA n) := PresentedGroup.of
    let b0 := b ⟨k, by omega⟩
    let b1 := b ⟨k + 1, by omega⟩
    let b2 := b ⟨k + 2, by omega⟩
    let A01 := b0 * b0
    let A12 := b1 * b1
    let A23 := b2 * b2
    let z012 := (b0 * b1) ^ 3
    w3 (aBurauHom n z012) (aBurauHom n A23) ≠ 1 ∧
    w3 (aBurauHom n A01) (aBurauHom n A12) ≠ 1 ∧
    aBurauHom n A01 * aBurauHom n A12 ≠ aBurauHom n A12 * aBurauHom n A01 := by
  intro b b0 b1 b2 A01 A12 A23 z012
  have hb0 : aBurauHom n b0 = burauUnit n ⟨k + (0 : Fin 3).val, by omega⟩ := artinHom_of _ _ _ _
  have hb1 : aBurauHom n b1 = burauUnit n ⟨k + (1 : Fin 3).val, by omega⟩ := artinHom_of _ _ _ _
  have hb2 : aBurauHom n b2 = burauUnit n ⟨k + (2 : Fin 3).val, by omega⟩ := artinHom_of _ _ _ _
  let g0 : ↥(block4Subgroup n k) := ⟨burauUnit n ⟨k + 0, by omega⟩,
    burauMat_isBlock4 hk 0, burauInv_isBlock4 hk 0⟩
  let g1 : ↥(block4Subgroup n k) := ⟨burauUnit n ⟨k + 1, by omega⟩,
    burauMat_isBlock4 hk 1, burauInv_isBlock4 hk 1⟩
  let g2 : ↥(block4Subgroup n k) := ⟨burauUnit n ⟨k + 2, by omega⟩,
    burauMat_isBlock4 hk 2, burauInv_isBlock4 hk 2⟩
  have hs0 : sub4UnitHom n k hk g0 = burauUnit 4 0 :=
    Units.ext (sub4_burauMat hk 0)
  have hs1 : sub4UnitHom n k hk g1 = burauUnit 4 1 :=
    Units.ext (sub4_burauMat hk 1)
  have hs2 : sub4UnitHom n k hk g2 = burauUnit 4 2 :=
    Units.ext (sub4_burauMat hk 2)
  obtain ⟨hw1, hw2, hnc⟩ := burau4_evals
  simp only [A01, A12, A23, z012, map_mul, map_pow, hb0, hb1, hb2]
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have hsub : w3 ((g0 * g1) ^ 3) (g2 * g2) = 1 := Subtype.ext heq
    have hmap := congrArg (sub4UnitHom n k hk) hsub
    simp only [map_w3, map_mul, map_pow, map_one, hs0, hs1, hs2] at hmap
    exact hw1 hmap
  · intro heq
    have hsub : w3 (g0 * g0) (g1 * g1) = 1 := Subtype.ext heq
    have hmap := congrArg (sub4UnitHom n k hk) hsub
    simp only [map_w3, map_mul, map_one, hs0, hs1] at hmap
    exact hw2 hmap
  · intro heq
    have hsub : (g0 * g0) * (g1 * g1) = (g1 * g1) * (g0 * g0) := Subtype.ext heq
    have hmap := congrArg (sub4UnitHom n k hk) hsub
    simp only [map_mul, hs0, hs1] at hmap
    exact hnc hmap

/-- Winding-number evaluations on any consecutive triple `(b_k, b_{k+1}, b_{k+2})` in `B_n`! -/
private lemma a_triple_wind_evals (n k : ℕ) (hk : k + 3 < n) :
    let b : Fin (n - 1) → ArtinGroup (coxeterA n) := PresentedGroup.of
    let b0 := b ⟨k, by omega⟩
    let b1 := b ⟨k + 1, by omega⟩
    let b2 := b ⟨k + 2, by omega⟩
    let A01 := b0 * b0
    let A23 := b2 * b2
    let z012 := (b0 * b1) ^ 3
    let D4sq := (b0 * b1 * b2) ^ 4
    let e0 : Sym2 (Fin n) := s(⟨k, by omega⟩, ⟨k + 1, by omega⟩)
    let e1 : Sym2 (Fin n) := s(⟨k + 1, by omega⟩, ⟨k + 2, by omega⟩)
    let e2 : Sym2 (Fin n) := s(⟨k + 2, by omega⟩, ⟨k + 3, by omega⟩)
    (aWindHom n A01).perm = 1 ∧ (aWindHom n A23).perm = 1 ∧
    (aWindHom n z012).perm = 1 ∧ (aWindHom n D4sq).perm = 1 ∧
    (aWindHom n A01).vec e0 = 2 ∧ (aWindHom n A01).vec e1 = 0 ∧ (aWindHom n A01).vec e2 = 0 ∧
    (aWindHom n A23).vec e2 = 2 ∧ (aWindHom n A23).vec e1 = 0 ∧
    (aWindHom n z012).vec e1 = 2 ∧ (aWindHom n z012).vec e2 = 0 ∧
    (aWindHom n D4sq).vec e1 = 2 ∧ (aWindHom n D4sq).vec e2 = 2 := by
  intro b b0 b1 b2 A01 A23 z012 D4sq e0 e1 e2
  -- Define a 4-block restriction homomorphism from `Wind (Sym2 (Fin n))`? Even simpler:
  -- Map `Fin 4 → Fin n` (`i ↦ k + i`)! Since `b0, b1, b2` ONLY permute `{k, k+1, k+2, k+3}`,
  -- push forward `Wind (Sym2 (Fin 4))` along `emb : Fin 4 ↪ Fin n`!
  let emb : Fin 4 ↪ Fin n := ⟨fun r => ⟨k + r.val, by omega⟩, fun r s h => by
    apply Fin.ext; have := Fin.mk.inj h; omega⟩
  have hemb_val : ∀ r : Fin 4, (emb r).val = k + r.val := fun _ => rfl
  let p0 : Fin n := ⟨k, by omega⟩
  let p1 : Fin n := ⟨k + 1, by omega⟩
  let p2 : Fin n := ⟨k + 2, by omega⟩
  let p3 : Fin n := ⟨k + 3, by omega⟩
  have h01 : p0 ≠ p1 := by intro h; have := Fin.mk.inj h; omega
  have h02 : p0 ≠ p2 := by intro h; have := Fin.mk.inj h; omega
  have h03 : p0 ≠ p3 := by intro h; have := Fin.mk.inj h; omega
  have h12 : p1 ≠ p2 := by intro h; have := Fin.mk.inj h; omega
  have h13 : p1 ≠ p3 := by intro h; have := Fin.mk.inj h; omega
  have h23 : p2 ≠ p3 := by intro h; have := Fin.mk.inj h; omega
  have hb0 : aWindHom n b0 = aWindGen n ⟨k, by omega⟩ := artinHom_of _ _ _ _
  have hb1 : aWindHom n b1 = aWindGen n ⟨k + 1, by omega⟩ := artinHom_of _ _ _ _
  have hb2 : aWindHom n b2 = aWindGen n ⟨k + 2, by omega⟩ := artinHom_of _ _ _ _
  -- Check `perm = 1` via `Sym2.map_map`:
  have hsw0 : sym2SwapPerm (n := n) ⟨k, by omega⟩ = sym2Perm (Equiv.swap p0 p1) := rfl
  have hsw1 : sym2SwapPerm (n := n) ⟨k + 1, by omega⟩ = sym2Perm (Equiv.swap p1 p2) := rfl
  have hsw2 : sym2SwapPerm (n := n) ⟨k + 2, by omega⟩ = sym2Perm (Equiv.swap p2 p3) := rfl
  have hsym2Perm_mul : ∀ (q₁ q₂ : Equiv.Perm (Fin n)),
      sym2Perm q₁ * sym2Perm q₂ = sym2Perm (q₁ * q₂) := fun q₁ q₂ => by
    ext e; induction e using Sym2.ind with | _ x y => simp [sym2Perm, Sym2.map_mk]
  have hperm_A01 : (aWindHom n A01).perm = 1 := by
    simp only [A01, map_mul, hb0]
    change sym2SwapPerm ⟨k, by omega⟩ * sym2SwapPerm ⟨k, by omega⟩ = 1
    rw [hsw0, hsym2Perm_mul]; ext e; induction e using Sym2.ind with
    | _ x y => simp [sym2Perm, Sym2.map_mk]
  have hperm_A23 : (aWindHom n A23).perm = 1 := by
    simp only [A23, map_mul, hb2]
    change sym2SwapPerm ⟨k + 2, by omega⟩ * sym2SwapPerm ⟨k + 2, by omega⟩ = 1
    rw [hsw2, hsym2Perm_mul]; ext e; induction e using Sym2.ind with
    | _ x y => simp [sym2Perm, Sym2.map_mk]
  have hperm_z012 : (aWindHom n z012).perm = 1 := by
    simp only [z012, map_pow, map_mul, hb0, hb1]
    have hp : (aWindGen n ⟨k, by omega⟩ * aWindGen n ⟨k + 1, by omega⟩).perm =
        sym2Perm (Equiv.swap p0 p1 * Equiv.swap p1 p2) := by
      change sym2SwapPerm ⟨k, by omega⟩ * sym2SwapPerm ⟨k + 1, by omega⟩ = _
      rw [hsw0, hsw1, hsym2Perm_mul]
    have hpow3 : ∀ (u : Wind (Sym2 (Fin n))), (u ^ 3).perm = u.perm ^ 3 := fun u => by
      simp [pow_succ]; rfl
    rw [hpow3, hp]
    ext e; induction e using Sym2.ind with
    | _ x y =>
      have h3 : ∀ z : Fin n, ((Equiv.swap p0 p1 * Equiv.swap p1 p2) ^ 3) z = z := by
        intro z
        by_cases hz0 : z = p0
        · subst hz0
          simp [pow_succ, Equiv.swap_apply_of_ne_of_ne, h01, h02, h12, h01.symm, h02.symm,
            h12.symm]
        · by_cases hz1 : z = p1
          · subst hz1
            simp [pow_succ, Equiv.swap_apply_of_ne_of_ne, h01, h02, h12, h01.symm, h02.symm,
              h12.symm]
          · by_cases hz2 : z = p2
            · subst hz2
              simp [pow_succ, Equiv.swap_apply_of_ne_of_ne, h01, h02, h12, h01.symm, h02.symm,
                h12.symm]
            · simp [pow_succ, Equiv.swap_apply_of_ne_of_ne, hz0, hz1, hz2]
      have hsm3 : ∀ (q : Equiv.Perm (Fin n)) (a b : Fin n),
          ((sym2Perm q) ^ 3) s(a, b) = s((q ^ 3) a, (q ^ 3) b) := fun q a b => by
        simp [pow_succ, hsym2Perm_mul, sym2Perm, Sym2.map_mk]
      rw [hsm3, h3 x, h3 y]; rfl
  have hperm_D4sq : (aWindHom n D4sq).perm = 1 := by
    simp only [D4sq, map_pow, map_mul, hb0, hb1, hb2]
    have hp : (aWindGen n ⟨k, by omega⟩ * aWindGen n ⟨k + 1, by omega⟩ *
        aWindGen n ⟨k + 2, by omega⟩).perm =
        sym2Perm (Equiv.swap p0 p1 * Equiv.swap p1 p2 * Equiv.swap p2 p3) := by
      change sym2SwapPerm ⟨k, by omega⟩ * sym2SwapPerm ⟨k + 1, by omega⟩ *
        sym2SwapPerm ⟨k + 2, by omega⟩ = _
      rw [hsw0, hsw1, hsw2, hsym2Perm_mul, hsym2Perm_mul]
    have hpow4 : ∀ (u : Wind (Sym2 (Fin n))), (u ^ 4).perm = u.perm ^ 4 := fun u => by
      simp [pow_succ]; rfl
    rw [hpow4, hp]
    ext e; induction e using Sym2.ind with
    | _ x y =>
      have h4 : ∀ z : Fin n,
          ((Equiv.swap p0 p1 * Equiv.swap p1 p2 * Equiv.swap p2 p3) ^ 4) z = z := by
        intro z
        by_cases hz0 : z = p0
        · subst hz0; simp [pow_succ, Equiv.swap_apply_of_ne_of_ne, h01, h02, h03, h12, h13, h23,
            h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
        · by_cases hz1 : z = p1
          · subst hz1; simp [pow_succ, Equiv.swap_apply_of_ne_of_ne, h01, h02, h03, h12, h13, h23,
              h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
          · by_cases hz2 : z = p2
            · subst hz2; simp [pow_succ, Equiv.swap_apply_of_ne_of_ne, h01, h02, h03, h12, h13, h23,
                h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
            · by_cases hz3 : z = p3
              · subst hz3
                simp [pow_succ, Equiv.swap_apply_of_ne_of_ne, h01, h02, h03, h12, h13, h23,
                  h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
              · simp [pow_succ, Equiv.swap_apply_of_ne_of_ne, hz0, hz1, hz2, hz3]
      have hsm4 : ∀ (q : Equiv.Perm (Fin n)) (a b : Fin n),
          ((sym2Perm q) ^ 4) s(a, b) = s((q ^ 4) a, (q ^ 4) b) := fun q a b => by
        simp [pow_succ, hsym2Perm_mul, sym2Perm, Sym2.map_mk]
      rw [hsm4, h4 x, h4 y]; rfl
  -- Now evaluate `.vec` on `e0, e1, e2` via a 4-element `Fin 4` restriction lemma!
  -- `Fin 4` restriction of `Wind (Sym2 (Fin n))` preserving `Set.range (Sym2.map emb)`:
  let embS : Sym2 (Fin 4) → Sym2 (Fin n) := Sym2.map emb
  have hembS_inj : Function.Injective embS := Sym2.map.injective emb.injective
  have hres_mul : ∀ (u v : Wind (Sym2 (Fin n))) (u4 v4 : Wind (Sym2 (Fin 4))),
      (∀ e : Sym2 (Fin 4),
        u.vec (embS e) = u4.vec e ∧ u.perm.symm (embS e) = embS (u4.perm.symm e)) →
      (∀ e : Sym2 (Fin 4),
        v.vec (embS e) = v4.vec e ∧ v.perm.symm (embS e) = embS (v4.perm.symm e)) →
      ∀ e : Sym2 (Fin 4),
        (u * v).vec (embS e) = (u4 * v4).vec e ∧
        (u * v).perm.symm (embS e) = embS ((u4 * v4).perm.symm e) := by
    intro u v u4 v4 hu hv e
    constructor
    · change u.vec (embS e) + v.vec (u.perm.symm (embS e)) = u4.vec e + v4.vec (u4.perm.symm e)
      rw [(hu e).1, (hu e).2, (hv _).1]
    · change v.perm.symm (u.perm.symm (embS e)) = embS (v4.perm.symm (u4.perm.symm e))
      rw [(hu e).2, (hv _).2]
  have hres_gen : ∀ r : Fin 3, ∀ e : Sym2 (Fin 4),
      (aWindGen n ⟨k + r.val, by omega⟩).vec (embS e) = (aWindGen 4 r).vec e ∧
      (aWindGen n ⟨k + r.val, by omega⟩).perm.symm (embS e) =
        embS ((aWindGen 4 r).perm.symm e) := by
    intro r e
    constructor
    · simp only [aWindGen, windGen]
      have heq : embS e = s(⟨k + r.val, by omega⟩, ⟨k + r.val + 1, by omega⟩) ↔
          e = s(⟨r.val, by omega⟩, ⟨r.val + 1, by omega⟩) := by
        have hr : (s(⟨k + r.val, by omega⟩, ⟨k + r.val + 1, by omega⟩) : Sym2 (Fin n)) =
            embS s(⟨r.val, by omega⟩, ⟨r.val + 1, by omega⟩) := by
          change s(⟨k + r.val, _⟩, ⟨k + r.val + 1, _⟩) = Sym2.map emb s(_, _)
          rw [Sym2.map_mk]
          congr 1 <;> exact Fin.ext (by rw [hemb_val]; omega)
        rw [hr, hembS_inj.eq_iff]
      simp [heq]
    · induction e using Sym2.ind with
      | _ x y =>
        change Sym2.map (Equiv.swap (⟨k + r.val, _⟩ : Fin n) ⟨k + r.val + 1, _⟩).symm
            (Sym2.map emb s(x, y)) =
          Sym2.map emb (Sym2.map (Equiv.swap (⟨r.val, _⟩ : Fin 4) ⟨r.val + 1, _⟩).symm s(x, y))
        simp only [Equiv.symm_swap, Sym2.map_mk]
        have hsw : ∀ z : Fin 4,
            Equiv.swap (⟨k + r.val, by omega⟩ : Fin n) ⟨k + r.val + 1, by omega⟩ (emb z) =
              emb (Equiv.swap (⟨r.val, by omega⟩ : Fin 4) ⟨r.val + 1, by omega⟩ z) := by
          intro z
          by_cases hz1 : z = ⟨r.val, by omega⟩
          · subst hz1
            have : emb ⟨r.val, by omega⟩ = ⟨k + r.val, by omega⟩ := rfl
            rw [this, Equiv.swap_apply_left, Equiv.swap_apply_left]
            exact Fin.ext (by rw [hemb_val]; simp only [Fin.val_mk]; omega)
          · by_cases hz2 : z = ⟨r.val + 1, by omega⟩
            · subst hz2
              have : emb ⟨r.val + 1, by omega⟩ = ⟨k + r.val + 1, by omega⟩ :=
                Fin.ext (by rw [hemb_val]; simp only [Fin.val_mk]; omega)
              rw [this, Equiv.swap_apply_right, Equiv.swap_apply_right]; rfl
            · rw [Equiv.swap_apply_of_ne_of_ne hz1 hz2,
                  Equiv.swap_apply_of_ne_of_ne
                    (fun h => hz1 (Fin.ext (by
                      have hv := congrArg Fin.val h; rw [hemb_val] at hv
                      simp only [Fin.val_mk] at hv ⊢; omega)))
                    (fun h => hz2 (Fin.ext (by
                      have hv := congrArg Fin.val h; rw [hemb_val] at hv
                      simp only [Fin.val_mk] at hv ⊢; omega)))]
        rw [hsw x, hsw y]
  have hres0 : ∀ e : Sym2 (Fin 4),
      (aWindGen n ⟨k, by omega⟩).vec (embS e) = (aWindGen 4 0).vec e ∧
      (aWindGen n ⟨k, by omega⟩).perm.symm (embS e) = embS ((aWindGen 4 0).perm.symm e) := by
    simpa using hres_gen 0
  have hres1 : ∀ e : Sym2 (Fin 4),
      (aWindGen n ⟨k + 1, by omega⟩).vec (embS e) = (aWindGen 4 1).vec e ∧
      (aWindGen n ⟨k + 1, by omega⟩).perm.symm (embS e) = embS ((aWindGen 4 1).perm.symm e) := by
    simpa using hres_gen 1
  have hres2 : ∀ e : Sym2 (Fin 4),
      (aWindGen n ⟨k + 2, by omega⟩).vec (embS e) = (aWindGen 4 2).vec e ∧
      (aWindGen n ⟨k + 2, by omega⟩).perm.symm (embS e) = embS ((aWindGen 4 2).perm.symm e) := by
    simpa using hres_gen 2
  have hres_A01 := hres_mul _ _ _ _ hres0 hres0
  have hres_A23 := hres_mul _ _ _ _ hres2 hres2
  have hres_01 := hres_mul _ _ _ _ hres0 hres1
  have hres_z012 := hres_mul _ _ _ _ (hres_mul _ _ _ _ hres_01 hres_01) hres_01
  have hres_012 := hres_mul _ _ _ _ hres_01 hres2
  have hres_012_2 := hres_mul _ _ _ _ hres_012 hres_012
  have hres_D4sq := hres_mul _ _ _ _ hres_012_2 hres_012_2
  have he0 : e0 = embS s(0, 1) := rfl
  have he1 : e1 = embS s(1, 2) := rfl
  have he2 : e2 = embS s(2, 3) := rfl
  have hpow3_eq : ∀ x : Wind (Sym2 (Fin n)), x ^ 3 = x * x * x := fun x => by
    simp [pow_succ, mul_assoc]
  have hpow4_eq : ∀ x : Wind (Sym2 (Fin n)), x ^ 4 = (x * x) * (x * x) := fun x => by
    simp [pow_succ, mul_assoc]
  refine ⟨hperm_A01, hperm_A23, hperm_z012, hperm_D4sq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [A01, map_mul, hb0, he0]; rw [(hres_A01 s(0, 1)).1]; decide
  · simp only [A01, map_mul, hb0, he1]; rw [(hres_A01 s(1, 2)).1]; decide
  · simp only [A01, map_mul, hb0, he2]; rw [(hres_A01 s(2, 3)).1]; decide
  · simp only [A23, map_mul, hb2, he2]; rw [(hres_A23 s(2, 3)).1]; decide
  · simp only [A23, map_mul, hb2, he1]; rw [(hres_A23 s(1, 2)).1]; decide
  · simp only [z012, map_pow, map_mul, hb0, hb1, hpow3_eq, he1]
    rw [(hres_z012 s(1, 2)).1]; decide
  · simp only [z012, map_pow, map_mul, hb0, hb1, hpow3_eq, he2]
    rw [(hres_z012 s(2, 3)).1]; decide
  · simp only [D4sq, map_pow, map_mul, hb0, hb1, hb2, hpow4_eq, he1]
    rw [(hres_D4sq s(1, 2)).1]; decide
  · simp only [D4sq, map_pow, map_mul, hb0, hb1, hb2, hpow4_eq, he2]
    rw [(hres_D4sq s(2, 3)).1]; decide


/-! ### Section 13: B_4 fixed-vertex rigidity and main disproofs (`PBH_3`, `PBH_4`, `PBD_n`) -/

private lemma comm_sq_left {G : Type*} [Group G] {a b : G} (h : a * b = b * a) :
    (a * a) * b = b * (a * a) := by
  rw [mul_assoc, h, ← mul_assoc, h, mul_assoc]

private lemma comm_sq_right {G : Type*} [Group G] {a b : G} (h : a * b = b * a) :
    a * (b * b) = (b * b) * a :=
  (comm_sq_left h.symm).symm

private lemma comm_mul_left {G : Type*} [Group G] {a b c : G}
    (ha : a * c = c * a) (hb : b * c = c * b) : (a * b) * c = c * (a * b) := by
  rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

private lemma comm_mul_right {G : Type*} [Group G] {a b c : G}
    (ha : a * b = b * a) (hb : a * c = c * a) : a * (b * c) = (b * c) * a :=
  (comm_mul_left ha.symm hb.symm).symm

private lemma comm_conj_right {G : Type*} [Group G] {a b c : G}
    (hb : a * b = b * a) (hc : a * c = c * a) : a * (b * c * b⁻¹) = (b * c * b⁻¹) * a :=
  comm_mul_right (comm_mul_right hb hc) (comm_inv_left hb.symm).symm

private lemma comm_pow_left {G : Type*} [Group G] {a b : G} (h : a * b = b * a) (k : ℕ) :
    a ^ k * b = b * a ^ k :=
  (Commute.pow_left (show Commute a b from h) k).eq

private lemma comm_pow_right {G : Type*} [Group G] {a b : G} (h : a * b = b * a) (k : ℕ) :
    a * b ^ k = b ^ k * a :=
  (Commute.pow_right (show Commute a b from h) k).eq

private lemma z2Indep_subtype {G : Type*} [Group G] {P : Subgroup G} {x y : P}
    (h : Z2Indep (x : G) (y : G)) : Z2Indep x y :=
  ⟨Subtype.ext h.1, fun a b hab =>
    h.2 a b (by simpa using congrArg Subtype.val hab)⟩

private lemma z3Indep_subtype {G : Type*} [Group G] {P : Subgroup G} {x y z : P}
    (h : Z3Indep (x : G) (y : G) (z : G)) : Z3Indep x y z :=
  ⟨Subtype.ext h.1, Subtype.ext h.2.1, Subtype.ext h.2.2.1, fun a b c habc =>
    h.2.2.2 a b c (by simpa using congrArg Subtype.val habc)⟩

private lemma w3_ne_one_subtype {G : Type*} [Group G] {P : Subgroup G} {x y : P}
    (h : w3 (x : G) (y : G) ≠ 1) : w3 x y ≠ 1 :=
  w3_ne_one_of_hom P.subtype h

private lemma noncomm_subtype {G : Type*} [Group G] {P : Subgroup G} {x y : P}
    (h : (x : G) * y ≠ y * x) : x * y ≠ y * x :=
  noncomm_of_hom P.subtype h

private lemma z2Indep_of_z3Indep_12 {G : Type*} [Group G] {x y z : G}
    (h : Z3Indep x y z) : Z2Indep x y :=
  ⟨h.1, fun a b hab => by
    have := h.2.2.2 a b 0 (by simpa using hab)
    exact ⟨this.1, this.2.1⟩⟩

private lemma z2Indep_conj {G : Type*} [Group G] (c : G) {x y : G}
    (h : Z2Indep x y) : Z2Indep (c * x * c⁻¹) (c * y * c⁻¹) := by
  refine ⟨?_, fun a b hab => ?_⟩
  · calc (c * x * c⁻¹) * (c * y * c⁻¹) = c * (x * y) * c⁻¹ := by group
      _ = c * (y * x) * c⁻¹ := by rw [h.1]
      _ = (c * y * c⁻¹) * (c * x * c⁻¹) := by group
  · have h1 : (MulAut.conj c) (x ^ a * y ^ b) = 1 := by
      simpa [MulAut.conj_apply] using hab
    exact h.2 a b ((MulAut.conj c).injective (by simpa using h1))

private lemma z3Indep_conj {G : Type*} [Group G] (c : G) {x y z : G}
    (h : Z3Indep x y z) : Z3Indep (c * x * c⁻¹) (c * y * c⁻¹) (c * z * c⁻¹) := by
  refine ⟨?_, ?_, ?_, fun a b d habd => ?_⟩
  · calc (c * x * c⁻¹) * (c * y * c⁻¹) = c * (x * y) * c⁻¹ := by group
      _ = c * (y * x) * c⁻¹ := by rw [h.1]
      _ = (c * y * c⁻¹) * (c * x * c⁻¹) := by group
  · calc (c * x * c⁻¹) * (c * z * c⁻¹) = c * (x * z) * c⁻¹ := by group
      _ = c * (z * x) * c⁻¹ := by rw [h.2.1]
      _ = (c * z * c⁻¹) * (c * x * c⁻¹) := by group
  · calc (c * y * c⁻¹) * (c * z * c⁻¹) = c * (y * z) * c⁻¹ := by group
      _ = c * (z * y) * c⁻¹ := by rw [h.2.2.1]
      _ = (c * z * c⁻¹) * (c * y * c⁻¹) := by group
  · have h1 : (MulAut.conj c) (x ^ a * y ^ b * z ^ d) = 1 := by
      simpa [MulAut.conj_apply] using habd
    exact h.2.2.2 a b d ((MulAut.conj c).injective (by simpa using h1))

private lemma w3_ne_one_conj {G : Type*} [Group G] (c : G) {x y : G}
    (h : w3 x y ≠ 1) : w3 (c * x * c⁻¹) (c * y * c⁻¹) ≠ 1 :=
  w3_ne_one_of_hom (MulAut.conj c⁻¹).toMonoidHom (by
    simpa [MulAut.conj_apply, mul_assoc] using h)

private lemma noncomm_conj {G : Type*} [Group G] (c : G) {x y : G}
    (h : x * y ≠ y * x) : (c * x * c⁻¹) * (c * y * c⁻¹) ≠ (c * y * c⁻¹) * (c * x * c⁻¹) :=
  noncomm_of_hom (MulAut.conj c⁻¹).toMonoidHom (by
    simpa [MulAut.conj_apply, mul_assoc] using h)

private lemma conj_comm {G : Type*} [Group G] (c : G) {x y : G} (h : x * y = y * x) :
    (c * x * c⁻¹) * (c * y * c⁻¹) = (c * y * c⁻¹) * (c * x * c⁻¹) := by
  calc (c * x * c⁻¹) * (c * y * c⁻¹) = c * (x * y) * c⁻¹ := by group
    _ = c * (y * x) * c⁻¹ := by rw [h]
    _ = (c * y * c⁻¹) * (c * x * c⁻¹) := by group

private lemma conj_elliptic_of_centralizer
    {G V : Type*} [Group G] {P : Subgroup G} [hN : P.Normal]
    {T : SimpleGraph V} [MulAction P V]
    (hT : T.IsTree)
    (hact : ∀ (g : P) (u v : V), T.Adj u v → T.Adj (g • u) (g • v))
    (hnoinv : ∀ (g : P) (u v : V), T.Adj u v → ¬ (g • u = v ∧ g • v = u))
    (hedge : ∀ u v : V, T.Adj u v →
      NoZ2OrAbelian (MulAction.stabilizer P u ⊓ MulAction.stabilizer P v))
    {g x y z u v : G}
    (hg : g ∈ P) (hxP : x ∈ P) (hyP : y ∈ P) (hzP : z ∈ P) (huP : u ∈ P) (hvP : v ∈ P)
    (hx : x * g = g * x) (hy : y * g = g * y) (hz : z * g = g * z) (hz3 : Z3Indep x y z)
    (hu : u * g = g * u) (hv : v * g = g * v) (hw3 : w3 u v ≠ 1)
    (c : G) :
    ∃ p : V, (⟨c * g * c⁻¹, hN.conj_mem g hg c⟩ : P) • p = p :=
  elliptic_of_centralizer hT hact hnoinv hedge
    (x := ⟨c * x * c⁻¹, hN.conj_mem x hxP c⟩)
    (y := ⟨c * y * c⁻¹, hN.conj_mem y hyP c⟩)
    (z := ⟨c * z * c⁻¹, hN.conj_mem z hzP c⟩)
    (u := ⟨c * u * c⁻¹, hN.conj_mem u huP c⟩)
    (v := ⟨c * v * c⁻¹, hN.conj_mem v hvP c⟩)
    (Subtype.ext (conj_comm c hx))
    (Subtype.ext (conj_comm c hy))
    (Subtype.ext (conj_comm c hz))
    (z3Indep_subtype (z3Indep_conj c hz3))
    (Subtype.ext (conj_comm c hu))
    (Subtype.ext (conj_comm c hv))
    (w3_ne_one_subtype (w3_ne_one_conj c hw3))

private lemma elliptic_inv {H V : Type*} [Group H] [MulAction H V] {x : H}
    (hx : ∃ p : V, x • p = p) : ∃ p : V, x⁻¹ • p = p := by
  obtain ⟨p, hp⟩ := hx
  exact ⟨p, inv_smul_eq_iff.mpr hp.symm⟩

private lemma triangle_pairwise_fix {H V : Type*} [Group H] {T : SimpleGraph V} [MulAction H V]
    (hT : T.IsTree) (hact : ∀ (g : H) (u v : V), T.Adj u v → T.Adj (g • u) (g • v))
    {x y z w : H}
    (hx : ∃ p : V, x • p = p) (hy : ∃ p : V, y • p = p)
    (hz : ∃ p : V, z • p = p) (hw : ∃ p : V, w • p = p)
    (hprod : x * y * z = w)
    (hwx : w * x = x * w) (hwy : w * y = y * w) (hwz : w * z = z * w) :
    (∃ p : V, x • p = p ∧ y • p = p) ∧
    (∃ p : V, y • p = p ∧ z • p = p) ∧
    (∃ p : V, x • p = p ∧ z • p = p) := by
  have hxy : ∃ p : V, (x * y) • p = p := by
    have heq : x * y = w * z⁻¹ := by rw [← hprod]; group
    have hc : w * z⁻¹ = z⁻¹ * w := (comm_inv_left hwz.symm).symm
    obtain ⟨p, hp1, hp2⟩ := commuting_elliptic_inter hT hact hc hw (elliptic_inv hz)
    exact ⟨p, by rw [heq, mul_smul, hp2, hp1]⟩
  have hyz : ∃ p : V, (y * z) • p = p := by
    have heq : y * z = x⁻¹ * w := by rw [← hprod]; group
    have hc : x⁻¹ * w = w * x⁻¹ := comm_inv_left hwx.symm
    obtain ⟨p, hp1, hp2⟩ := commuting_elliptic_inter hT hact hc (elliptic_inv hx) hw
    exact ⟨p, by rw [heq, mul_smul, hp2, hp1]⟩
  have hzx : ∃ p : V, (z * x) • p = p := by
    have hzxy : z * x * y = w := by
      apply mul_right_cancel (b := z)
      calc z * x * y * z = z * (x * y * z) := by group
        _ = z * w := by rw [hprod]
        _ = w * z := hwz.symm
    have heq : z * x = w * y⁻¹ := by rw [← hzxy]; group
    have hc : w * y⁻¹ = y⁻¹ * w := (comm_inv_left hwy.symm).symm
    obtain ⟨p, hp1, hp2⟩ := commuting_elliptic_inter hT hact hc hw (elliptic_inv hy)
    exact ⟨p, by rw [heq, mul_smul, hp2, hp1]⟩
  refine ⟨serre_elliptic_product hT hact hx hy hxy,
    serre_elliptic_product hT hact hy hz hyz, ?_⟩
  obtain ⟨p, hpz, hpx⟩ := serre_elliptic_product hT hact hz hx hzx
  exact ⟨p, hpx, hpz⟩

def b4WordD4 : List (Fin 3) := [0, 1, 2, 0, 1, 0]
def b4WordD4Rev : List (Fin 3) := [0, 1, 0, 2, 1, 0]
def b4WordCox4 : List (Fin 3) := [0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2]

def b4Moves0 : List (ℕ × ℕ) := [(3, 1), (1, 2), (3, 4), (5, 1), (2, 0)]
def b4Moves1 : List (ℕ × ℕ) := [(0, 3), (2, 0), (4, 2)]
def b4Moves2 : List (ℕ × ℕ) := [(0, 1), (1, 5), (3, 3)]
def b4MovesSq : List (ℕ × ℕ) := [(8, 1), (6, 2), (8, 4), (7, 0), (10, 1), (8, 2), (6, 4), (5, 0)]
def b4MovesRev : List (ℕ × ℕ) := [(2, 1)]

private lemma b4_D4sq_comm {G : Type*} [Group G] {b0 b1 b2 : G}
    (h02 : b0 * b2 = b2 * b0)
    (h01 : b0 * b1 * b0 = b1 * b0 * b1)
    (h12 : b1 * b2 * b1 = b2 * b1 * b2) :
    b0 * (b0 * b1 * b2) ^ 4 = (b0 * b1 * b2) ^ 4 * b0 ∧
    b1 * (b0 * b1 * b2) ^ 4 = (b0 * b1 * b2) ^ 4 * b1 ∧
    b2 * (b0 * b1 * b2) ^ 4 = (b0 * b1 * b2) ^ 4 * b2 := by
  let g : Fin 3 → G := fun i => match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2
  have hg02 : g 0 * g 2 = g 2 * g 0 := h02
  have hg01 : g 0 * g 1 * g 0 = g 1 * g 0 * g 1 := h01
  have hg12 : g 1 * g 2 * g 1 = g 2 * g 1 * g 2 := h12
  have hc0 : b0 * evalFin3 g b4WordD4 = evalFin3 g b4WordD4 * b2 := by
    have h := applyB4Moves_sound g hg02 hg01 hg12 b4Moves0
      (w := 0 :: b4WordD4) (w' := b4WordD4 ++ [2]) (by decide)
    simpa [g, evalFin3, evalFin3_append, mul_assoc] using h
  have hc1 : b1 * evalFin3 g b4WordD4 = evalFin3 g b4WordD4 * b1 := by
    have h := applyB4Moves_sound g hg02 hg01 hg12 b4Moves1
      (w := 1 :: b4WordD4) (w' := b4WordD4 ++ [1]) (by decide)
    simpa [g, evalFin3, evalFin3_append, mul_assoc] using h
  have hc2 : b2 * evalFin3 g b4WordD4 = evalFin3 g b4WordD4 * b0 := by
    have h := applyB4Moves_sound g hg02 hg01 hg12 b4Moves2
      (w := 2 :: b4WordD4) (w' := b4WordD4 ++ [0]) (by decide)
    simpa [g, evalFin3, evalFin3_append, mul_assoc] using h
  have hsq : evalFin3 g b4WordD4 * evalFin3 g b4WordD4 = (b0 * b1 * b2) ^ 4 := by
    have h := applyB4Moves_sound g hg02 hg01 hg12 b4MovesSq
      (w := b4WordD4 ++ b4WordD4) (w' := b4WordCox4) (by decide)
    have hcox : evalFin3 g b4WordCox4 = (b0 * b1 * b2) ^ 4 := by
      simp [b4WordCox4, evalFin3, g, pow_succ, mul_assoc]
    rw [evalFin3_append, hcox] at h
    exact h
  rw [← hsq]
  refine ⟨?_, comm_sq_right hc1, ?_⟩
  · calc b0 * (evalFin3 g b4WordD4 * evalFin3 g b4WordD4)
        = (b0 * evalFin3 g b4WordD4) * evalFin3 g b4WordD4 := by rw [mul_assoc]
      _ = evalFin3 g b4WordD4 * (b2 * evalFin3 g b4WordD4) := by rw [hc0, mul_assoc]
      _ = (evalFin3 g b4WordD4 * evalFin3 g b4WordD4) * b0 := by rw [hc2, ← mul_assoc]
  · calc b2 * (evalFin3 g b4WordD4 * evalFin3 g b4WordD4)
        = (b2 * evalFin3 g b4WordD4) * evalFin3 g b4WordD4 := by rw [mul_assoc]
      _ = evalFin3 g b4WordD4 * (b0 * evalFin3 g b4WordD4) := by rw [hc2, mul_assoc]
      _ = (evalFin3 g b4WordD4 * evalFin3 g b4WordD4) * b2 := by rw [hc0, ← mul_assoc]

private lemma b4_D4sq_mem_pure {I : Type*} {m : I → I → ℕ} {i0 i1 i2 : I}
    (h02 : (PresentedGroup.of (rels := artinRels m) i0) * PresentedGroup.of i2 =
      PresentedGroup.of i2 * PresentedGroup.of i0)
    (h01 : (PresentedGroup.of (rels := artinRels m) i0) * PresentedGroup.of i1 *
      PresentedGroup.of i0 = PresentedGroup.of i1 * PresentedGroup.of i0 * PresentedGroup.of i1)
    (h12 : (PresentedGroup.of (rels := artinRels m) i1) * PresentedGroup.of i2 *
      PresentedGroup.of i1 = PresentedGroup.of i2 * PresentedGroup.of i1 * PresentedGroup.of i2) :
    ((PresentedGroup.of (rels := artinRels m) i0) * PresentedGroup.of i1 *
      PresentedGroup.of i2) ^ 4 ∈ (artinToCoxeter m).ker := by
  rw [MonoidHom.mem_ker]
  let s : Fin 3 → CoxeterGroup m := fun k =>
    match k with
    | ⟨0, _⟩ => PresentedGroup.of i0
    | ⟨1, _⟩ => PresentedGroup.of i1
    | ⟨2, _⟩ => PresentedGroup.of i2
  have hs02 : s 0 * s 2 = s 2 * s 0 := by
    have := congrArg (artinToCoxeter m) h02
    simpa [s, artinToCoxeter_of] using this
  have hs01 : s 0 * s 1 * s 0 = s 1 * s 0 * s 1 := by
    have := congrArg (artinToCoxeter m) h01
    simpa [s, artinToCoxeter_of] using this
  have hs12 : s 1 * s 2 * s 1 = s 2 * s 1 * s 2 := by
    have := congrArg (artinToCoxeter m) h12
    simpa [s, artinToCoxeter_of] using this
  have hsq : evalFin3 s b4WordD4 * evalFin3 s b4WordD4 = evalFin3 s b4WordCox4 := by
    have h := applyB4Moves_sound s hs02 hs01 hs12 b4MovesSq
      (w := b4WordD4 ++ b4WordD4) (w' := b4WordCox4) (by decide)
    simpa [evalFin3_append] using h
  have hrev := applyB4Moves_sound s hs02 hs01 hs12 b4MovesRev
    (w := b4WordD4) (w' := b4WordD4Rev) (by decide)
  have hpal : b4WordD4.reverse = b4WordD4Rev := by decide
  have hmul : evalFin3 s b4WordD4 * evalFin3 s b4WordD4 = 1 := by
    conv_lhs => arg 2; rw [hrev, ← hpal]
    exact evalFin3_rev_mul_eq_one s (fun k => by
      fin_cases k <;> exact coxeter_sq_eq_one m _) b4WordD4
  have hcox : evalFin3 s b4WordCox4 = (s 0 * s 1 * s 2) ^ 4 := by
    simp [b4WordCox4, evalFin3, pow_succ, mul_assoc]
  simp only [map_pow, map_mul, artinToCoxeter_of]
  change (s 0 * s 1 * s 2) ^ 4 = 1
  rw [← hcox, ← hsq, hmul]

private lemma braid3_z_comm {G : Type*} [Group G] {a b : G} (h : a * b * a = b * a * b) :
    a * (a * b) ^ 3 = (a * b) ^ 3 * a ∧ b * (a * b) ^ 3 = (a * b) ^ 3 * b := by
  have h1 : a * (a * b * a) = (a * b * a) * b := by
    calc a * (a * b * a) = a * (b * a * b) := by rw [h]
      _ = (a * b * a) * b := by group
  have h2 : b * (a * b * a) = (a * b * a) * a := by
    calc b * (a * b * a) = (b * a * b) * a := by group
      _ = (a * b * a) * a := by rw [← h]
  have hz : (a * b) ^ 3 = (a * b * a) * (a * b * a) := by
    calc (a * b) ^ 3 = a * b * a * (b * a * b) := by simp [pow_succ, mul_assoc]
      _ = (a * b * a) * (a * b * a) := by rw [← h]
  rw [hz]
  constructor
  · calc a * ((a * b * a) * (a * b * a)) = (a * (a * b * a)) * (a * b * a) := by rw [← mul_assoc]
      _ = (a * b * a) * (b * (a * b * a)) := by rw [h1, mul_assoc]
      _ = ((a * b * a) * (a * b * a)) * a := by rw [h2, ← mul_assoc]
  · calc b * ((a * b * a) * (a * b * a)) = (b * (a * b * a)) * (a * b * a) := by rw [← mul_assoc]
      _ = (a * b * a) * (a * (a * b * a)) := by rw [h2, mul_assoc]
      _ = ((a * b * a) * (a * b * a)) * b := by rw [h1, ← mul_assoc]

private lemma braid3_identities {G : Type*} [Group G] {a b : G} (h : a * b * a = b * a * b) :
    b * (a * a) * b⁻¹ = a⁻¹ * (b * b) * a ∧
    (a * a) * (b * (a * a) * b⁻¹) * (b * b) = (a * b) ^ 3 ∧
    (a * b) * (a * a) * (a * b)⁻¹ = b * b ∧
    (b * a) ^ 3 = (a * b) ^ 3 := by
  have hdual : b * (a * a) * b⁻¹ = a⁻¹ * (b * b) * a := by
    have hmul : a * (b * (a * a) * b⁻¹) = b * b * a := by
      calc a * (b * (a * a) * b⁻¹) = (a * b * a) * a * b⁻¹ := by group
        _ = (b * a * b) * a * b⁻¹ := by rw [h]
        _ = b * (a * b * a) * b⁻¹ := by group
        _ = b * (b * a * b) * b⁻¹ := by rw [h]
        _ = b * b * a := by group
    calc b * (a * a) * b⁻¹ = a⁻¹ * (a * (b * (a * a) * b⁻¹)) := by group
      _ = a⁻¹ * (b * b * a) := by rw [hmul]
      _ = a⁻¹ * (b * b) * a := by group
  have htri : (a * a) * (b * (a * a) * b⁻¹) * (b * b) = (a * b) ^ 3 := by
    calc (a * a) * (b * (a * a) * b⁻¹) * (b * b)
        = a * (a * b * a) * a * b := by group
      _ = a * (b * a * b) * a * b := by rw [h]
      _ = (a * b) ^ 3 := by simp [pow_succ, mul_assoc]
  have hconj : (a * b) * (a * a) * (a * b)⁻¹ = b * b := by
    have hstep : (a * b) * a = b * (a * b) := by simpa [mul_assoc] using h
    calc (a * b) * (a * a) * (a * b)⁻¹ = ((a * b) * a) * a * (a * b)⁻¹ := by group
      _ = (b * (a * b)) * a * (a * b)⁻¹ := by rw [hstep]
      _ = b * ((a * b) * a) * (a * b)⁻¹ := by group
      _ = b * (b * (a * b)) * (a * b)⁻¹ := by rw [hstep]
      _ = b * b := by group
  have hrev : (b * a) ^ 3 = (a * b) ^ 3 := by
    have hba : (b * a) ^ 3 = a⁻¹ * ((a * b) ^ 3 * a) := by
      simp [pow_succ, mul_assoc]
    rw [hba, ← (braid3_z_comm h).1]; group
  exact ⟨hdual, htri, hconj, hrev⟩

private lemma b4_identities {G : Type*} [Group G] {b0 b1 b2 : G}
    (h02 : b0 * b2 = b2 * b0)
    (h01 : b0 * b1 * b0 = b1 * b0 * b1)
    (h12 : b1 * b2 * b1 = b2 * b1 * b2) :
    (b0 * b0) * (b2 * b2) = (b2 * b2) * (b0 * b0) ∧
    (b2 * b1 * (b0 * b0) * b1⁻¹ * b2⁻¹) * (b1 * b1) =
      (b1 * b1) * (b2 * b1 * (b0 * b0) * b1⁻¹ * b2⁻¹) ∧
    (b1 * (b0 * b0) * b1⁻¹) * (b2 * b1 * (b0 * b0) * b1⁻¹ * b2⁻¹) * (b2 * b2) =
      b0⁻¹ * (b1 * b2) ^ 3 * b0 ∧
    (b0 * b0) * (b2 * b1 * (b0 * b0) * b1⁻¹ * b2⁻¹) * (b2 * (b1 * b1) * b2⁻¹) =
      b2 * (b0 * b1) ^ 3 * b2⁻¹ ∧
    (b0 * b1 * b2) * (b0 * b0) * (b0 * b1 * b2)⁻¹ = b1 * b1 ∧
    (b0 * b1 * b2) * (b1 * b1) * (b0 * b1 * b2)⁻¹ = b2 * b2 ∧
    (b0 * b1 * b2) * (b0 * b1) ^ 3 * (b0 * b1 * b2)⁻¹ = (b1 * b2) ^ 3 ∧
    b0 * (b1 * b1) * b0⁻¹ = (b0 * b0) * (b1 * (b0 * b0) * b1⁻¹) * (b0 * b0)⁻¹ := by
  obtain ⟨hA02, htri012, _, _⟩ := braid3_identities h01
  obtain ⟨_, htri123, _, _⟩ := braid3_identities h12
  have hA01_b2 : (b0 * b0) * b2 = b2 * (b0 * b0) := comm_sq_left h02
  have hA23_b0 : b0 * (b2 * b2) = (b2 * b2) * b0 := comm_sq_right h02
  have hA01_A23 : (b0 * b0) * (b2 * b2) = (b2 * b2) * (b0 * b0) := comm_sq_right hA01_b2
  have hA03_eq_b0 : b2 * b1 * (b0 * b0) * b1⁻¹ * b2⁻¹ = b0⁻¹ * (b2 * (b1 * b1) * b2⁻¹) * b0 := by
    have h0i2 : b0⁻¹ * b2 = b2 * b0⁻¹ := comm_inv_left h02
    have h02i : b2⁻¹ * b0 = b0 * b2⁻¹ := comm_inv_left h02.symm
    calc b2 * b1 * (b0 * b0) * b1⁻¹ * b2⁻¹
        = b2 * (b1 * (b0 * b0) * b1⁻¹) * b2⁻¹ := by group
      _ = b2 * (b0⁻¹ * (b1 * b1) * b0) * b2⁻¹ := by rw [hA02]
      _ = (b2 * b0⁻¹) * (b1 * b1) * (b0 * b2⁻¹) := by group
      _ = (b0⁻¹ * b2) * (b1 * b1) * (b2⁻¹ * b0) := by rw [← h0i2, ← h02i]
      _ = b0⁻¹ * (b2 * (b1 * b1) * b2⁻¹) * b0 := by group
  have hinv12 : b2 * b1⁻¹ * b2⁻¹ = b1⁻¹ * b2⁻¹ * b1 := by
    apply mul_left_cancel (a := b2 * b1)
    apply mul_right_cancel (b := b2 * b1)
    calc (b2 * b1) * (b2 * b1⁻¹ * b2⁻¹) * (b2 * b1) = b2 * b1 * b2 := by group
      _ = b1 * b2 * b1 := h12.symm
      _ = (b2 * b1) * (b1⁻¹ * b2⁻¹ * b1) * (b2 * b1) := by group
  have hb1_A03 : b1 * (b2 * b1 * (b0 * b0) * b1⁻¹ * b2⁻¹) =
      (b2 * b1 * (b0 * b0) * b1⁻¹ * b2⁻¹) * b1 := by
    calc b1 * (b2 * b1 * (b0 * b0) * b1⁻¹ * b2⁻¹)
        = (b1 * b2 * b1) * (b0 * b0) * b1⁻¹ * b2⁻¹ := by group
      _ = (b2 * b1 * b2) * (b0 * b0) * b1⁻¹ * b2⁻¹ := by rw [h12]
      _ = b2 * b1 * (b2 * (b0 * b0)) * b1⁻¹ * b2⁻¹ := by group
      _ = b2 * b1 * ((b0 * b0) * b2) * b1⁻¹ * b2⁻¹ := by rw [← hA01_b2]
      _ = b2 * b1 * (b0 * b0) * (b2 * b1⁻¹ * b2⁻¹) := by group
      _ = b2 * b1 * (b0 * b0) * (b1⁻¹ * b2⁻¹ * b1) := by rw [hinv12]
      _ = (b2 * b1 * (b0 * b0) * b1⁻¹ * b2⁻¹) * b1 := by group
  have hA03_A12 : (b2 * b1 * (b0 * b0) * b1⁻¹ * b2⁻¹) * (b1 * b1) =
      (b1 * b1) * (b2 * b1 * (b0 * b0) * b1⁻¹ * b2⁻¹) := comm_sq_right hb1_A03.symm
  have htri023 : (b1 * (b0 * b0) * b1⁻¹) * (b2 * b1 * (b0 * b0) * b1⁻¹ * b2⁻¹) * (b2 * b2) =
      b0⁻¹ * (b1 * b2) ^ 3 * b0 := by
    have hA23' : b0⁻¹ * (b2 * b2) * b0 = b2 * b2 := by
      rw [mul_assoc, ← hA23_b0, ← mul_assoc, inv_mul_cancel, one_mul]
    calc (b1 * (b0 * b0) * b1⁻¹) * (b2 * b1 * (b0 * b0) * b1⁻¹ * b2⁻¹) * (b2 * b2)
        = (b0⁻¹ * (b1 * b1) * b0) * (b0⁻¹ * (b2 * (b1 * b1) * b2⁻¹) * b0) *
            (b0⁻¹ * (b2 * b2) * b0) := by rw [hA02, hA03_eq_b0, hA23']
      _ = b0⁻¹ * ((b1 * b1) * (b2 * (b1 * b1) * b2⁻¹) * (b2 * b2)) * b0 := by group
      _ = b0⁻¹ * (b1 * b2) ^ 3 * b0 := by rw [htri123]
  have htri013 : (b0 * b0) * (b2 * b1 * (b0 * b0) * b1⁻¹ * b2⁻¹) * (b2 * (b1 * b1) * b2⁻¹) =
      b2 * (b0 * b1) ^ 3 * b2⁻¹ := by
    have hA01' : b2 * (b0 * b0) * b2⁻¹ = b0 * b0 := by
      rw [← hA01_b2, mul_inv_cancel_right]
    calc (b0 * b0) * (b2 * b1 * (b0 * b0) * b1⁻¹ * b2⁻¹) * (b2 * (b1 * b1) * b2⁻¹)
        = (b2 * (b0 * b0) * b2⁻¹) * (b2 * (b1 * (b0 * b0) * b1⁻¹) * b2⁻¹) *
            (b2 * (b1 * b1) * b2⁻¹) := by rw [hA01']; group
      _ = b2 * ((b0 * b0) * (b1 * (b0 * b0) * b1⁻¹) * (b1 * b1)) * b2⁻¹ := by group
      _ = b2 * (b0 * b1) ^ 3 * b2⁻¹ := by rw [htri012]
  have hc012_0 : (b0 * b1 * b2) * b0 = b1 * (b0 * b1 * b2) := by
    calc (b0 * b1 * b2) * b0 = b0 * b1 * (b2 * b0) := by group
      _ = (b0 * b1 * b0) * b2 := by rw [← h02]; group
      _ = (b1 * b0 * b1) * b2 := by rw [h01]
      _ = b1 * (b0 * b1 * b2) := by group
  have hc012_1 : (b0 * b1 * b2) * b1 = b2 * (b0 * b1 * b2) := by
    calc (b0 * b1 * b2) * b1 = b0 * (b1 * b2 * b1) := by group
      _ = b0 * (b2 * b1 * b2) := by rw [h12]
      _ = (b0 * b2) * b1 * b2 := by group
      _ = (b2 * b0) * b1 * b2 := by rw [h02]
      _ = b2 * (b0 * b1 * b2) := by group
  have hcA01 : (b0 * b1 * b2) * (b0 * b0) * (b0 * b1 * b2)⁻¹ = b1 * b1 := by
    calc (b0 * b1 * b2) * (b0 * b0) * (b0 * b1 * b2)⁻¹
        = ((b0 * b1 * b2) * b0) * b0 * (b0 * b1 * b2)⁻¹ := by group
      _ = (b1 * (b0 * b1 * b2)) * b0 * (b0 * b1 * b2)⁻¹ := by rw [hc012_0]
      _ = b1 * ((b0 * b1 * b2) * b0) * (b0 * b1 * b2)⁻¹ := by group
      _ = b1 * (b1 * (b0 * b1 * b2)) * (b0 * b1 * b2)⁻¹ := by rw [hc012_0]
      _ = b1 * b1 := by group
  have hcA12 : (b0 * b1 * b2) * (b1 * b1) * (b0 * b1 * b2)⁻¹ = b2 * b2 := by
    calc (b0 * b1 * b2) * (b1 * b1) * (b0 * b1 * b2)⁻¹
        = ((b0 * b1 * b2) * b1) * b1 * (b0 * b1 * b2)⁻¹ := by group
      _ = (b2 * (b0 * b1 * b2)) * b1 * (b0 * b1 * b2)⁻¹ := by rw [hc012_1]
      _ = b2 * ((b0 * b1 * b2) * b1) * (b0 * b1 * b2)⁻¹ := by group
      _ = b2 * (b2 * (b0 * b1 * b2)) * (b0 * b1 * b2)⁻¹ := by rw [hc012_1]
      _ = b2 * b2 := by group
  have hcz : (b0 * b1 * b2) * (b0 * b1) ^ 3 * (b0 * b1 * b2)⁻¹ = (b1 * b2) ^ 3 := by
    have hstep : (b0 * b1 * b2) * (b0 * b1) * (b0 * b1 * b2)⁻¹ = b1 * b2 := by
      calc (b0 * b1 * b2) * (b0 * b1) * (b0 * b1 * b2)⁻¹
          = ((b0 * b1 * b2) * b0) * b1 * (b0 * b1 * b2)⁻¹ := by group
        _ = b1 * ((b0 * b1 * b2) * b1) * (b0 * b1 * b2)⁻¹ := by rw [hc012_0]; group
        _ = b1 * (b2 * (b0 * b1 * b2)) * (b0 * b1 * b2)⁻¹ := by rw [hc012_1]
        _ = b1 * b2 := by group
    have hpow : (MulAut.conj (b0 * b1 * b2)) ((b0 * b1) ^ 3) =
        ((MulAut.conj (b0 * b1 * b2)) (b0 * b1)) ^ 3 :=
      map_pow (MulAut.conj (b0 * b1 * b2)) (b0 * b1) 3
    change (MulAut.conj (b0 * b1 * b2)) ((b0 * b1) ^ 3) = (b1 * b2) ^ 3
    rw [hpow]
    change ((b0 * b1 * b2) * (b0 * b1) * (b0 * b1 * b2)⁻¹) ^ 3 = (b1 * b2) ^ 3
    rw [hstep]
  have hb0_A12 : b0 * (b1 * b1) * b0⁻¹ = (b0 * b0) * (b1 * (b0 * b0) * b1⁻¹) * (b0 * b0)⁻¹ := by
    have h1 : b1 * b1 = b0 * (b1 * (b0 * b0) * b1⁻¹) * b0⁻¹ := by rw [hA02]; group
    calc b0 * (b1 * b1) * b0⁻¹ = b0 * (b0 * (b1 * (b0 * b0) * b1⁻¹) * b0⁻¹) * b0⁻¹ := by rw [h1]
      _ = (b0 * b0) * (b1 * (b0 * b0) * b1⁻¹) * (b0 * b0)⁻¹ := by group
  exact ⟨hA01_A23, hA03_A12, htri023, htri013, hcA01, hcA12, hcz, hb0_A12⟩

/-- Core `B_4` tree-rigidity lemma: any `B_4` subgroup whose squares and `D_4^2` lie in a normal
subgroup `P` acting on a tree without inversions and with `NoZ2OrAbelian` edge stabilizers fixes
a unique vertex, uniquely determined by `{A01, A12, z012}` and equally by `{A12, A23, z123}`. -/
private lemma b4_fixes_unique_vertex
    {G V : Type*} [Group G] {P : Subgroup G} [hN : P.Normal]
    {T : SimpleGraph V} [MulAction P V]
    (hT : T.IsTree)
    (hact : ∀ (g : P) (u v : V), T.Adj u v → T.Adj (g • u) (g • v))
    (hnoinv : ∀ (g : P) (u v : V), T.Adj u v → ¬ (g • u = v ∧ g • v = u))
    (hedge : ∀ u v : V, T.Adj u v →
      NoZ2OrAbelian (MulAction.stabilizer P u ⊓ MulAction.stabilizer P v))
    {b0 b1 b2 : G}
    (h02 : b0 * b2 = b2 * b0)
    (h01 : b0 * b1 * b0 = b1 * b0 * b1)
    (h12 : b1 * b2 * b1 = b2 * b1 * b2)
    (hp0 : b0 * b0 ∈ P) (hp1 : b1 * b1 ∈ P) (hp2 : b2 * b2 ∈ P)
    (hpD : (b0 * b1 * b2) ^ 4 ∈ P)
    (hZ3_A01 : Z3Indep (b0 * b0) (b2 * b2) ((b0 * b1 * b2) ^ 4))
    (hZ3_z012 : Z3Indep (b0 * b0) ((b0 * b1) ^ 3) ((b0 * b1 * b2) ^ 4))
    (hw3_A01 : w3 ((b0 * b1) ^ 3) (b2 * b2) ≠ 1)
    (hw3_z012 : w3 (b0 * b0) (b1 * b1) ≠ 1)
    (hnc_01 : (b0 * b0) * (b1 * b1) ≠ (b1 * b1) * (b0 * b0)) :
    ∃ v : V,
      (∀ p : P, ((p : G) = b0 * b0 ∨ (p : G) = b1 * b1 ∨ (p : G) = b2 * b2 ∨
        (p : G) = b1 * (b0 * b0) * b1⁻¹ ∨ (p : G) = b2 * (b1 * b1) * b2⁻¹ ∨
        (p : G) = b2 * b1 * (b0 * b0) * b1⁻¹ * b2⁻¹ ∨
        (p : G) = (b0 * b1) ^ 3 ∨ (p : G) = (b1 * b2) ^ 3) → p • v = v) ∧
      (∀ v' : V,
        (∀ p : P, ((p : G) = b0 * b0 ∨ (p : G) = b1 * b1 ∨ (p : G) = (b0 * b1) ^ 3) →
          p • v' = v') → v' = v) ∧
      (∀ v' : V,
        (∀ p : P, ((p : G) = b1 * b1 ∨ (p : G) = b2 * b2 ∨ (p : G) = (b1 * b2) ^ 3) →
          p • v' = v') → v' = v) := by
  classical
  obtain ⟨hD0, hD1, hD2⟩ := b4_D4sq_comm h02 h01 h12
  obtain ⟨hz012_0, hz012_1⟩ := braid3_z_comm h01
  obtain ⟨hz123_1, hz123_2⟩ := braid3_z_comm h12
  obtain ⟨hA02_dual, htri012, hconj01, _⟩ := braid3_identities h01
  obtain ⟨_, htri123, hconj12, _⟩ := braid3_identities h12
  obtain ⟨hA01_A23, hA03_A12, htri023, htri013, hcA01, hcA12, hcz, _⟩ := b4_identities h02 h01 h12
  -- Membership in `P`
  have hp02 : b1 * (b0 * b0) * b1⁻¹ ∈ P := hN.conj_mem _ hp0 b1
  have hp13 : b2 * (b1 * b1) * b2⁻¹ ∈ P := hN.conj_mem _ hp1 b2
  have hp03 : b2 * b1 * (b0 * b0) * b1⁻¹ * b2⁻¹ ∈ P := by
    have : b2 * b1 * (b0 * b0) * b1⁻¹ * b2⁻¹ = (b2 * b1) * (b0 * b0) * (b2 * b1)⁻¹ := by group
    rw [this]; exact hN.conj_mem _ hp0 (b2 * b1)
  have hpz012 : (b0 * b1) ^ 3 ∈ P := by rw [← htri012]; exact P.mul_mem (P.mul_mem hp0 hp02) hp1
  have hpz123 : (b1 * b2) ^ 3 ∈ P := by rw [← htri123]; exact P.mul_mem (P.mul_mem hp1 hp13) hp2
  have hpz023 : b0⁻¹ * (b1 * b2) ^ 3 * b0 ∈ P := by
    have : b0⁻¹ * (b1 * b2) ^ 3 * b0 = b0⁻¹ * (b1 * b2) ^ 3 * (b0⁻¹)⁻¹ := by simp
    rw [this]; exact hN.conj_mem _ hpz123 b0⁻¹
  have hpz013 : b2 * (b0 * b1) ^ 3 * b2⁻¹ ∈ P := hN.conj_mem _ hpz012 b2
  -- Commutativity helpers
  have hD_A01 : (b0 * b1 * b2) ^ 4 * (b0 * b0) = (b0 * b0) * (b0 * b1 * b2) ^ 4 :=
    comm_sq_right hD0.symm
  have hD_z012 : (b0 * b1 * b2) ^ 4 * (b0 * b1) ^ 3 = (b0 * b1) ^ 3 * (b0 * b1 * b2) ^ 4 :=
    comm_pow_right (comm_mul_right hD0.symm hD1.symm) 3
  have hz012_A01 : (b0 * b1) ^ 3 * (b0 * b0) = (b0 * b0) * (b0 * b1) ^ 3 :=
    comm_sq_right hz012_0.symm
  have hz012_A12 : (b0 * b1) ^ 3 * (b1 * b1) = (b1 * b1) * (b0 * b1) ^ 3 :=
    comm_sq_right hz012_1.symm
  have hz012_A02 : (b0 * b1) ^ 3 * (b1 * (b0 * b0) * b1⁻¹) =
      (b1 * (b0 * b0) * b1⁻¹) * (b0 * b1) ^ 3 :=
    comm_conj_right hz012_1.symm hz012_A01
  have hz123_A12 : (b1 * b2) ^ 3 * (b1 * b1) = (b1 * b1) * (b1 * b2) ^ 3 :=
    comm_sq_right hz123_1.symm
  have hz123_A23 : (b1 * b2) ^ 3 * (b2 * b2) = (b2 * b2) * (b1 * b2) ^ 3 :=
    comm_sq_right hz123_2.symm
  have hz123_A13 : (b1 * b2) ^ 3 * (b2 * (b1 * b1) * b2⁻¹) =
      (b2 * (b1 * b1) * b2⁻¹) * (b1 * b2) ^ 3 :=
    comm_conj_right hz123_2.symm hz123_A12
  -- Ellipticity of every conjugate of `b0 * b0` and `(b0 * b1) ^ 3`
  have hell_A01_conj : ∀ c : G,
      ∃ p : V, (⟨c * (b0 * b0) * c⁻¹, hN.conj_mem _ hp0 c⟩ : P) • p = p :=
    conj_elliptic_of_centralizer hT hact hnoinv hedge
      hp0 hp0 hp2 hpD hpz012 hp2 rfl hA01_A23.symm hD_A01 hZ3_A01
      hz012_A01 hA01_A23.symm hw3_A01
  have hell_z012_conj : ∀ c : G,
      ∃ p : V, (⟨c * (b0 * b1) ^ 3 * c⁻¹, hN.conj_mem _ hpz012 c⟩ : P) • p = p :=
    conj_elliptic_of_centralizer hT hact hnoinv hedge
      hpz012 hp0 hpz012 hpD hp0 hp1 hz012_A01.symm rfl hD_z012 hZ3_z012
      hz012_A01.symm hz012_A12.symm hw3_z012
  let p01 : P := ⟨b0 * b0, hp0⟩
  let p12 : P := ⟨b1 * b1, hp1⟩
  let p23 : P := ⟨b2 * b2, hp2⟩
  let p02 : P := ⟨b1 * (b0 * b0) * b1⁻¹, hp02⟩
  let p13 : P := ⟨b2 * (b1 * b1) * b2⁻¹, hp13⟩
  let p03 : P := ⟨b2 * b1 * (b0 * b0) * b1⁻¹ * b2⁻¹, hp03⟩
  let pz012 : P := ⟨(b0 * b1) ^ 3, hpz012⟩
  let pz123 : P := ⟨(b1 * b2) ^ 3, hpz123⟩
  let pz023 : P := ⟨b0⁻¹ * (b1 * b2) ^ 3 * b0, hpz023⟩
  let pz013 : P := ⟨b2 * (b0 * b1) ^ 3 * b2⁻¹, hpz013⟩
  have hell_of_eq : ∀ {q : P} {c : G}, (q : G) = c * (b0 * b0) * c⁻¹ → ∃ v : V, q • v = v := by
    intro q c hq
    obtain ⟨v, hv⟩ := hell_A01_conj c
    exact ⟨v, by rwa [show q = ⟨c * (b0 * b0) * c⁻¹, hN.conj_mem _ hp0 c⟩ from Subtype.ext hq]⟩
  have hellz_of_eq : ∀ {q : P} {c : G}, (q : G) = c * (b0 * b1) ^ 3 * c⁻¹ → ∃ v : V, q • v = v := by
    intro q c hq
    obtain ⟨v, hv⟩ := hell_z012_conj c
    exact ⟨v, by rwa [show q = ⟨c * (b0 * b1) ^ 3 * c⁻¹, hN.conj_mem _ hpz012 c⟩ from
      Subtype.ext hq]⟩
  have he01 : ∃ v, p01 • v = v := hell_of_eq (c := 1) (by simp [p01])
  have he02 : ∃ v, p02 • v = v := hell_of_eq (c := b1) rfl
  have he12 : ∃ v, p12 • v = v := hell_of_eq (c := b0 * b1) hconj01.symm
  have he13 : ∃ v, p13 • v = v := hell_of_eq (c := b2 * (b0 * b1)) (by
    change b2 * (b1 * b1) * b2⁻¹ = _
    rw [← hconj01]; group)
  have he23 : ∃ v, p23 • v = v := hell_of_eq (c := (b1 * b2) * (b0 * b1)) (by
    change b2 * b2 = _
    calc b2 * b2 = (b1 * b2) * (b1 * b1) * (b1 * b2)⁻¹ := hconj12.symm
      _ = (b1 * b2) * ((b0 * b1) * (b0 * b0) * (b0 * b1)⁻¹) * (b1 * b2)⁻¹ := by rw [hconj01]
      _ = ((b1 * b2) * (b0 * b1)) * (b0 * b0) * ((b1 * b2) * (b0 * b1))⁻¹ := by group)
  have he03 : ∃ v, p03 • v = v := hell_of_eq (c := b2 * b1) (by
    change b2 * b1 * (b0 * b0) * b1⁻¹ * b2⁻¹ = _; group)
  have hez012 : ∃ v, pz012 • v = v := hellz_of_eq (c := 1) (by simp [pz012])
  have hez013 : ∃ v, pz013 • v = v := hellz_of_eq (c := b2) rfl
  have hez123 : ∃ v, pz123 • v = v := hellz_of_eq (c := b0 * b1 * b2) hcz.symm
  have hez023 : ∃ v, pz023 • v = v := hellz_of_eq (c := b1 * b2) (by
    change b0⁻¹ * (b1 * b2) ^ 3 * b0 = _
    rw [← hcz]; group)
  -- Four triangle pairwise intersections
  have ht012 := triangle_pairwise_fix hT hact he01 he02 he12 hez012
    (Subtype.ext htri012) (Subtype.ext hz012_A01) (Subtype.ext hz012_A02) (Subtype.ext hz012_A12)
  have ht123 := triangle_pairwise_fix hT hact he12 he13 he23 hez123
    (Subtype.ext htri123) (Subtype.ext hz123_A12) (Subtype.ext hz123_A13) (Subtype.ext hz123_A23)
  have hz023_A02 : (b0⁻¹ * (b1 * b2) ^ 3 * b0) * (b1 * (b0 * b0) * b1⁻¹) =
      (b1 * (b0 * b0) * b1⁻¹) * (b0⁻¹ * (b1 * b2) ^ 3 * b0) := by
    rw [hA02_dual]
    have h := conj_comm b0⁻¹ hz123_A12
    simpa [inv_inv] using h
  have hz023_A03 : (b0⁻¹ * (b1 * b2) ^ 3 * b0) * (b2 * b1 * (b0 * b0) * b1⁻¹ * b2⁻¹) =
      (b2 * b1 * (b0 * b0) * b1⁻¹ * b2⁻¹) * (b0⁻¹ * (b1 * b2) ^ 3 * b0) := by
    have hA03_b0 : b2 * b1 * (b0 * b0) * b1⁻¹ * b2⁻¹ = b0⁻¹ * (b2 * (b1 * b1) * b2⁻¹) * b0 := by
      have h0i2 : b0⁻¹ * b2 = b2 * b0⁻¹ := comm_inv_left h02
      have h02i : b2⁻¹ * b0 = b0 * b2⁻¹ := comm_inv_left h02.symm
      calc b2 * b1 * (b0 * b0) * b1⁻¹ * b2⁻¹
          = b2 * (b1 * (b0 * b0) * b1⁻¹) * b2⁻¹ := by group
        _ = b2 * (b0⁻¹ * (b1 * b1) * b0) * b2⁻¹ := by rw [hA02_dual]
        _ = (b2 * b0⁻¹) * (b1 * b1) * (b0 * b2⁻¹) := by group
        _ = (b0⁻¹ * b2) * (b1 * b1) * (b2⁻¹ * b0) := by rw [← h0i2, ← h02i]
        _ = b0⁻¹ * (b2 * (b1 * b1) * b2⁻¹) * b0 := by group
    rw [hA03_b0]
    have h := conj_comm b0⁻¹ hz123_A13
    simpa [inv_inv] using h
  have hz023_A23 : (b0⁻¹ * (b1 * b2) ^ 3 * b0) * (b2 * b2) =
      (b2 * b2) * (b0⁻¹ * (b1 * b2) ^ 3 * b0) := by
    have hA23_b0 : b0⁻¹ * (b2 * b2) * b0 = b2 * b2 := by
      rw [mul_assoc, ← comm_sq_right h02, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [← hA23_b0]
    have h := conj_comm b0⁻¹ hz123_A23
    simpa [inv_inv] using h
  have ht023 := triangle_pairwise_fix hT hact he02 he03 he23 hez023
    (Subtype.ext htri023) (Subtype.ext hz023_A02) (Subtype.ext hz023_A03) (Subtype.ext hz023_A23)
  have hz013_A01 : (b2 * (b0 * b1) ^ 3 * b2⁻¹) * (b0 * b0) =
      (b0 * b0) * (b2 * (b0 * b1) ^ 3 * b2⁻¹) := by
    have hA01_b2 : b2 * (b0 * b0) * b2⁻¹ = b0 * b0 := by
      rw [← comm_sq_left h02, mul_inv_cancel_right]
    rw [← hA01_b2]
    exact conj_comm b2 hz012_A01
  have hz013_A03 : (b2 * (b0 * b1) ^ 3 * b2⁻¹) * (b2 * b1 * (b0 * b0) * b1⁻¹ * b2⁻¹) =
      (b2 * b1 * (b0 * b0) * b1⁻¹ * b2⁻¹) * (b2 * (b0 * b1) ^ 3 * b2⁻¹) := by
    have hA03_b2 : b2 * b1 * (b0 * b0) * b1⁻¹ * b2⁻¹ = b2 * (b1 * (b0 * b0) * b1⁻¹) * b2⁻¹ := by
      group
    rw [hA03_b2]
    exact conj_comm b2 hz012_A02
  have hz013_A13 : (b2 * (b0 * b1) ^ 3 * b2⁻¹) * (b2 * (b1 * b1) * b2⁻¹) =
      (b2 * (b1 * b1) * b2⁻¹) * (b2 * (b0 * b1) ^ 3 * b2⁻¹) :=
    conj_comm b2 hz012_A12
  have ht013 := triangle_pairwise_fix hT hact he01 he03 he13 hez013
    (Subtype.ext htri013) (Subtype.ext hz013_A01) (Subtype.ext hz013_A03) (Subtype.ext hz013_A13)
  have hpw_01_23 : ∃ v, p01 • v = v ∧ p23 • v = v :=
    commuting_elliptic_inter hT hact (Subtype.ext hA01_A23) he01 he23
  have hpw_03_12 : ∃ v, p03 • v = v ∧ p12 • v = v :=
    commuting_elliptic_inter hT hact (Subtype.ext hA03_A12) he03 he12
  -- Helly #1 on `{p01, p02, p03, p12, p23}`
  let S1 : Fin 5 → P
    | ⟨0, _⟩ => p01 | ⟨1, _⟩ => p02 | ⟨2, _⟩ => p03 | ⟨3, _⟩ => p12 | ⟨4, _⟩ => p23
  obtain ⟨v1, hv1⟩ := helly_finset hT (Finset.univ : Finset (Fin 5))
    ⟨0, Finset.mem_univ _⟩ (fun i => {v : V | S1 i • v = v})
    (fun i _ => isConvex_fix hT hact (S1 i))
    (fun i _ j _ => by
      fin_cases i <;> fin_cases j <;> dsimp [S1]
      · obtain ⟨v, hv⟩ := he01; exact ⟨v, hv, hv⟩
      · exact ht012.1
      · exact ht013.1
      · exact ht012.2.2
      · exact hpw_01_23
      · obtain ⟨v, h1, h2⟩ := ht012.1; exact ⟨v, h2, h1⟩
      · obtain ⟨v, hv⟩ := he02; exact ⟨v, hv, hv⟩
      · exact ht023.1
      · exact ht012.2.1
      · exact ht023.2.2
      · obtain ⟨v, h1, h2⟩ := ht013.1; exact ⟨v, h2, h1⟩
      · obtain ⟨v, h1, h2⟩ := ht023.1; exact ⟨v, h2, h1⟩
      · obtain ⟨v, hv⟩ := he03; exact ⟨v, hv, hv⟩
      · exact hpw_03_12
      · exact ht023.2.1
      · obtain ⟨v, h1, h2⟩ := ht012.2.2; exact ⟨v, h2, h1⟩
      · obtain ⟨v, h1, h2⟩ := ht012.2.1; exact ⟨v, h2, h1⟩
      · obtain ⟨v, h1, h2⟩ := hpw_03_12; exact ⟨v, h2, h1⟩
      · obtain ⟨v, hv⟩ := he12; exact ⟨v, hv, hv⟩
      · exact ht123.2.2
      · obtain ⟨v, h1, h2⟩ := hpw_01_23; exact ⟨v, h2, h1⟩
      · obtain ⟨v, h1, h2⟩ := ht023.2.2; exact ⟨v, h2, h1⟩
      · obtain ⟨v, h1, h2⟩ := ht023.2.1; exact ⟨v, h2, h1⟩
      · obtain ⟨v, h1, h2⟩ := ht123.2.2; exact ⟨v, h2, h1⟩
      · obtain ⟨v, hv⟩ := he23; exact ⟨v, hv, hv⟩)
  simp only [Set.mem_iInter, Finset.mem_univ, forall_true_left, Set.mem_setOf_eq] at hv1
  have hv1_01 : p01 • v1 = v1 := hv1 0
  have hv1_02 : p02 • v1 = v1 := hv1 1
  have hv1_03 : p03 • v1 = v1 := hv1 2
  have hv1_12 : p12 • v1 = v1 := hv1 3
  have hv1_23 : p23 • v1 = v1 := hv1 4
  -- Helly #2 on `{p01, p13, p03, p12, p23}`
  let S2 : Fin 5 → P
    | ⟨0, _⟩ => p01 | ⟨1, _⟩ => p13 | ⟨2, _⟩ => p03 | ⟨3, _⟩ => p12 | ⟨4, _⟩ => p23
  obtain ⟨v2, hv2⟩ := helly_finset hT (Finset.univ : Finset (Fin 5))
    ⟨0, Finset.mem_univ _⟩ (fun i => {v : V | S2 i • v = v})
    (fun i _ => isConvex_fix hT hact (S2 i))
    (fun i _ j _ => by
      fin_cases i <;> fin_cases j <;> dsimp [S2]
      · obtain ⟨v, hv⟩ := he01; exact ⟨v, hv, hv⟩
      · exact ht013.2.2
      · exact ht013.1
      · exact ht012.2.2
      · exact hpw_01_23
      · obtain ⟨v, h1, h2⟩ := ht013.2.2; exact ⟨v, h2, h1⟩
      · obtain ⟨v, hv⟩ := he13; exact ⟨v, hv, hv⟩
      · obtain ⟨v, h1, h2⟩ := ht013.2.1; exact ⟨v, h2, h1⟩
      · obtain ⟨v, h1, h2⟩ := ht123.1; exact ⟨v, h2, h1⟩
      · exact ht123.2.1
      · obtain ⟨v, h1, h2⟩ := ht013.1; exact ⟨v, h2, h1⟩
      · exact ht013.2.1
      · obtain ⟨v, hv⟩ := he03; exact ⟨v, hv, hv⟩
      · exact hpw_03_12
      · exact ht023.2.1
      · obtain ⟨v, h1, h2⟩ := ht012.2.2; exact ⟨v, h2, h1⟩
      · exact ht123.1
      · obtain ⟨v, h1, h2⟩ := hpw_03_12; exact ⟨v, h2, h1⟩
      · obtain ⟨v, hv⟩ := he12; exact ⟨v, hv, hv⟩
      · exact ht123.2.2
      · obtain ⟨v, h1, h2⟩ := hpw_01_23; exact ⟨v, h2, h1⟩
      · obtain ⟨v, h1, h2⟩ := ht123.2.1; exact ⟨v, h2, h1⟩
      · obtain ⟨v, h1, h2⟩ := ht023.2.1; exact ⟨v, h2, h1⟩
      · obtain ⟨v, h1, h2⟩ := ht123.2.2; exact ⟨v, h2, h1⟩
      · obtain ⟨v, hv⟩ := he23; exact ⟨v, hv, hv⟩)
  simp only [Set.mem_iInter, Finset.mem_univ, forall_true_left, Set.mem_setOf_eq] at hv2
  have hv2_01 : p01 • v2 = v2 := hv2 0
  have hv2_13 : p13 • v2 = v2 := hv2 1
  have hv2_12 : p12 • v2 = v2 := hv2 3
  have hv2_23 : p23 • v2 = v2 := hv2 4
  have hv12 : v1 = v2 := unique_fixed_vertex hT hact hedge
    hv1_01 hv2_01 hv1_23 hv2_23 hv1_01 hv2_01 hv1_12 hv2_12
    (z2Indep_subtype (z2Indep_of_z3Indep_12 hZ3_A01)) (noncomm_subtype hnc_01)
  have hv1_13 : p13 • v1 = v1 := hv12 ▸ hv2_13
  have hv1_z012 : pz012 • v1 = v1 := by
    have heq : pz012 = p01 * p02 * p12 := Subtype.ext htri012.symm
    rw [heq, mul_smul, mul_smul, hv1_12, hv1_02, hv1_01]
  have hv1_z123 : pz123 • v1 = v1 := by
    have heq : pz123 = p12 * p13 * p23 := Subtype.ext htri123.symm
    rw [heq, mul_smul, mul_smul, hv1_23, hv1_13, hv1_12]
  have hZ2_12z : Z2Indep (b1 * b1) ((b1 * b2) ^ 3) := by
    have := z2Indep_conj (b0 * b1 * b2) (z2Indep_of_z3Indep_12 hZ3_z012)
    rwa [hcA01, hcz] at this
  have hnc_12 : (b1 * b1) * (b2 * b2) ≠ (b2 * b2) * (b1 * b1) := by
    have := noncomm_conj (b0 * b1 * b2) hnc_01
    rwa [hcA01, hcA12] at this
  refine ⟨v1, ?_, ?_, ?_⟩
  · intro p hp
    rcases hp with h | h | h | h | h | h | h | h
    · rwa [show p = p01 from Subtype.ext h]
    · rwa [show p = p12 from Subtype.ext h]
    · rwa [show p = p23 from Subtype.ext h]
    · rwa [show p = p02 from Subtype.ext h]
    · rwa [show p = p13 from Subtype.ext h]
    · rwa [show p = p03 from Subtype.ext h]
    · rwa [show p = pz012 from Subtype.ext h]
    · rwa [show p = pz123 from Subtype.ext h]
  · intro v' hv'
    exact unique_fixed_vertex hT hact hedge
      (hv' p01 (Or.inl rfl)) hv1_01
      (hv' pz012 (Or.inr (Or.inr rfl))) hv1_z012
      (hv' p01 (Or.inl rfl)) hv1_01
      (hv' p12 (Or.inr (Or.inl rfl))) hv1_12
      (z2Indep_subtype (z2Indep_of_z3Indep_12 hZ3_z012)) (noncomm_subtype hnc_01)
  · intro v' hv'
    exact unique_fixed_vertex hT hact hedge
      (hv' p12 (Or.inl rfl)) hv1_12
      (hv' pz123 (Or.inr (Or.inr rfl))) hv1_z123
      (hv' p12 (Or.inl rfl)) hv1_12
      (hv' p23 (Or.inr (Or.inl rfl))) hv1_23
      (z2Indep_subtype hZ2_12z) (noncomm_subtype hnc_12)

/-- Conjugated `B_4` fixed vertex package: for every `g : G`, the conjugate triple
`(g b0 g⁻¹, g b1 g⁻¹, g b2 g⁻¹)` has a unique fixed vertex `v(g)`, and right-multiplying `g`
by `b0`, `b1`, or `b2` leaves `v(g)` unchanged. -/
private lemma b4_conj_family
    {G V : Type*} [Group G] {P : Subgroup G} [hN : P.Normal]
    {T : SimpleGraph V} [MulAction P V]
    (hT : T.IsTree)
    (hact : ∀ (g : P) (u v : V), T.Adj u v → T.Adj (g • u) (g • v))
    (hnoinv : ∀ (g : P) (u v : V), T.Adj u v → ¬ (g • u = v ∧ g • v = u))
    (hedge : ∀ u v : V, T.Adj u v →
      NoZ2OrAbelian (MulAction.stabilizer P u ⊓ MulAction.stabilizer P v))
    {b0 b1 b2 : G}
    (h02 : b0 * b2 = b2 * b0)
    (h01 : b0 * b1 * b0 = b1 * b0 * b1)
    (h12 : b1 * b2 * b1 = b2 * b1 * b2)
    (hp0 : b0 * b0 ∈ P) (hp1 : b1 * b1 ∈ P) (hp2 : b2 * b2 ∈ P)
    (hpD : (b0 * b1 * b2) ^ 4 ∈ P)
    (hZ3_A01 : Z3Indep (b0 * b0) (b2 * b2) ((b0 * b1 * b2) ^ 4))
    (hZ3_z012 : Z3Indep (b0 * b0) ((b0 * b1) ^ 3) ((b0 * b1 * b2) ^ 4))
    (hw3_A01 : w3 ((b0 * b1) ^ 3) (b2 * b2) ≠ 1)
    (hw3_z012 : w3 (b0 * b0) (b1 * b1) ≠ 1)
    (hnc_01 : (b0 * b0) * (b1 * b1) ≠ (b1 * b1) * (b0 * b0)) :
    ∃ f : G → V,
      (∀ (g : G) (p : P),
        ((p : G) = g * (b0 * b0) * g⁻¹ ∨ (p : G) = g * (b1 * b1) * g⁻¹ ∨
         (p : G) = g * (b2 * b2) * g⁻¹ ∨ (p : G) = g * ((b0 * b1) ^ 3) * g⁻¹ ∨
         (p : G) = g * ((b1 * b2) ^ 3) * g⁻¹) → p • f g = f g) ∧
      (∀ (g : G) (v' : V),
        (∀ p : P, ((p : G) = g * (b0 * b0) * g⁻¹ ∨ (p : G) = g * (b1 * b1) * g⁻¹ ∨
          (p : G) = g * ((b0 * b1) ^ 3) * g⁻¹) → p • v' = v') → v' = f g) ∧
      (∀ (g : G) (v' : V),
        (∀ p : P, ((p : G) = g * (b1 * b1) * g⁻¹ ∨ (p : G) = g * (b2 * b2) * g⁻¹ ∨
          (p : G) = g * ((b1 * b2) ^ 3) * g⁻¹) → p • v' = v') → v' = f g) ∧
      (∀ g : G, f (g * b0) = f g ∧ f (g * b1) = f g ∧ f (g * b2) = f g) := by
  classical
  have hex : ∀ g : G, ∃ v : V,
      (∀ p : P, ((p : G) = g * (b0 * b0) * g⁻¹ ∨ (p : G) = g * (b1 * b1) * g⁻¹ ∨
        (p : G) = g * (b2 * b2) * g⁻¹ ∨ (p : G) = g * (b1 * (b0 * b0) * b1⁻¹) * g⁻¹ ∨
        (p : G) = g * (b2 * (b1 * b1) * b2⁻¹) * g⁻¹ ∨
        (p : G) = g * (b2 * b1 * (b0 * b0) * b1⁻¹ * b2⁻¹) * g⁻¹ ∨
        (p : G) = g * ((b0 * b1) ^ 3) * g⁻¹ ∨ (p : G) = g * ((b1 * b2) ^ 3) * g⁻¹) →
        p • v = v) ∧
      (∀ v' : V,
        (∀ p : P, ((p : G) = g * (b0 * b0) * g⁻¹ ∨ (p : G) = g * (b1 * b1) * g⁻¹ ∨
          (p : G) = g * ((b0 * b1) ^ 3) * g⁻¹) → p • v' = v') → v' = v) ∧
      (∀ v' : V,
        (∀ p : P, ((p : G) = g * (b1 * b1) * g⁻¹ ∨ (p : G) = g * (b2 * b2) * g⁻¹ ∨
          (p : G) = g * ((b1 * b2) ^ 3) * g⁻¹) → p • v' = v') → v' = v) := by
    intro g
    set c0 := g * b0 * g⁻¹
    set c1 := g * b1 * g⁻¹
    set c2 := g * b2 * g⁻¹
    have hsq0 : c0 * c0 = g * (b0 * b0) * g⁻¹ := by simp [c0, mul_assoc]
    have hsq1 : c1 * c1 = g * (b1 * b1) * g⁻¹ := by simp [c1, mul_assoc]
    have hsq2 : c2 * c2 = g * (b2 * b2) * g⁻¹ := by simp [c2, mul_assoc]
    have hc02 : c1 * (c0 * c0) * c1⁻¹ = g * (b1 * (b0 * b0) * b1⁻¹) * g⁻¹ := by
      dsimp only [c0, c1]; group
    have hc13 : c2 * (c1 * c1) * c2⁻¹ = g * (b2 * (b1 * b1) * b2⁻¹) * g⁻¹ := by
      dsimp only [c1, c2]; group
    have hc03 : c2 * c1 * (c0 * c0) * c1⁻¹ * c2⁻¹ =
        g * (b2 * b1 * (b0 * b0) * b1⁻¹ * b2⁻¹) * g⁻¹ := by
      dsimp only [c0, c1, c2]; group
    have hcz012 : (c0 * c1) ^ 3 = g * ((b0 * b1) ^ 3) * g⁻¹ := by
      have := map_pow (MulAut.conj g) (b0 * b1) 3
      simpa [MulAut.conj_apply, c0, c1, mul_assoc] using this.symm
    have hcz123 : (c1 * c2) ^ 3 = g * ((b1 * b2) ^ 3) * g⁻¹ := by
      have := map_pow (MulAut.conj g) (b1 * b2) 3
      simpa [MulAut.conj_apply, c1, c2, mul_assoc] using this.symm
    have hcD : (c0 * c1 * c2) ^ 4 = g * ((b0 * b1 * b2) ^ 4) * g⁻¹ := by
      have := map_pow (MulAut.conj g) (b0 * b1 * b2) 4
      simpa [MulAut.conj_apply, c0, c1, c2, mul_assoc] using this.symm
    have hr02 : c0 * c2 = c2 * c0 := conj_comm g h02
    have hr01 : c0 * c1 * c0 = c1 * c0 * c1 := by
      calc c0 * c1 * c0 = g * (b0 * b1 * b0) * g⁻¹ := by dsimp only [c0, c1]; group
        _ = g * (b1 * b0 * b1) * g⁻¹ := by rw [h01]
        _ = c1 * c0 * c1 := by dsimp only [c0, c1]; group
    have hr12 : c1 * c2 * c1 = c2 * c1 * c2 := by
      calc c1 * c2 * c1 = g * (b1 * b2 * b1) * g⁻¹ := by dsimp only [c1, c2]; group
        _ = g * (b2 * b1 * b2) * g⁻¹ := by rw [h12]
        _ = c2 * c1 * c2 := by dsimp only [c1, c2]; group
    obtain ⟨v, hv1, hv2, hv3⟩ := b4_fixes_unique_vertex hT hact hnoinv hedge
      hr02 hr01 hr12
      (by rw [hsq0]; exact hN.conj_mem _ hp0 g)
      (by rw [hsq1]; exact hN.conj_mem _ hp1 g)
      (by rw [hsq2]; exact hN.conj_mem _ hp2 g)
      (by rw [hcD]; exact hN.conj_mem _ hpD g)
      (by rw [hsq0, hsq2, hcD]; exact z3Indep_conj g hZ3_A01)
      (by rw [hsq0, hcz012, hcD]; exact z3Indep_conj g hZ3_z012)
      (by rw [hcz012, hsq2]; exact w3_ne_one_conj g hw3_A01)
      (by rw [hsq0, hsq1]; exact w3_ne_one_conj g hw3_z012)
      (by rw [hsq0, hsq1]; exact noncomm_conj g hnc_01)
    rw [hc02, hc13, hc03, hsq0, hsq1, hsq2, hcz012, hcz123] at hv1
    rw [hsq0, hsq1, hcz012] at hv2
    rw [hsq1, hsq2, hcz123] at hv3
    exact ⟨v, hv1, hv2, hv3⟩
  let f : G → V := fun g => (hex g).choose
  have hf_spec : ∀ g, _ := fun g => (hex g).choose_spec
  obtain ⟨hz012_0, hz012_1⟩ := braid3_z_comm h01
  obtain ⟨_, hz123_2⟩ := braid3_z_comm h12
  obtain ⟨_, _, _, _, _, _, _, hb0_A12⟩ := b4_identities h02 h01 h12
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro g p hp
    apply (hf_spec g).1 p
    rcases hp with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  · exact fun g => (hf_spec g).2.1
  · exact fun g => (hf_spec g).2.2
  · intro g
    refine ⟨?_, ?_, ?_⟩
    · symm
      apply (hf_spec (g * b0)).2.1 (f g)
      intro p hp
      rcases hp with h | h | h
      · apply (hf_spec g).1 p
        exact Or.inl (by rw [h]; group)
      · have hmul : (p : G) = (g * (b0 * b0) * g⁻¹) *
            (g * (b1 * (b0 * b0) * b1⁻¹) * g⁻¹) * (g * (b0 * b0) * g⁻¹)⁻¹ := by
          calc (p : G) = g * (b0 * (b1 * b1) * b0⁻¹) * g⁻¹ := by rw [h]; group
            _ = g * ((b0 * b0) * (b1 * (b0 * b0) * b1⁻¹) * (b0 * b0)⁻¹) * g⁻¹ := by rw [hb0_A12]
            _ = _ := by group
        let q1 : P := ⟨g * (b0 * b0) * g⁻¹, hN.conj_mem _ hp0 g⟩
        let q2 : P := ⟨g * (b1 * (b0 * b0) * b1⁻¹) * g⁻¹,
          hN.conj_mem _ (hN.conj_mem _ hp0 b1) g⟩
        have hp_eq : p = q1 * q2 * q1⁻¹ := Subtype.ext hmul
        have hq1 : q1 • f g = f g := (hf_spec g).1 q1 (Or.inl rfl)
        have hq1i : q1⁻¹ • f g = f g := inv_smul_eq_iff.mpr hq1.symm
        have hq2 : q2 • f g = f g := (hf_spec g).1 q2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        rw [hp_eq, mul_smul, mul_smul, hq1i, hq2, hq1]
      · apply (hf_spec g).1 p
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
          calc (p : G) = g * (b0 * (b0 * b1) ^ 3 * b0⁻¹) * g⁻¹ := by rw [h]; group
            _ = g * ((b0 * b1) ^ 3 * b0 * b0⁻¹) * g⁻¹ := by rw [hz012_0]
            _ = g * (b0 * b1) ^ 3 * g⁻¹ := by group)))))))
    · symm
      apply (hf_spec (g * b1)).2.1 (f g)
      intro p hp
      rcases hp with h | h | h
      · apply (hf_spec g).1 p
        exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [h]; group))))
      · apply (hf_spec g).1 p
        exact Or.inr (Or.inl (by rw [h]; group))
      · apply (hf_spec g).1 p
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
          calc (p : G) = g * (b1 * (b0 * b1) ^ 3 * b1⁻¹) * g⁻¹ := by rw [h]; group
            _ = g * ((b0 * b1) ^ 3 * b1 * b1⁻¹) * g⁻¹ := by rw [hz012_1]
            _ = g * (b0 * b1) ^ 3 * g⁻¹ := by group)))))))
    · symm
      apply (hf_spec (g * b2)).2.2 (f g)
      intro p hp
      rcases hp with h | h | h
      · apply (hf_spec g).1 p
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h]; group)))))
      · apply (hf_spec g).1 p
        exact Or.inr (Or.inr (Or.inl (by rw [h]; group)))
      · apply (hf_spec g).1 p
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
          calc (p : G) = g * (b2 * (b1 * b2) ^ 3 * b2⁻¹) * g⁻¹ := by rw [h]; group
            _ = g * ((b1 * b2) ^ 3 * b2 * b2⁻¹) * g⁻¹ := by rw [hz123_2]
            _ = g * (b1 * b2) ^ 3 * g⁻¹ := by group)))))))

private lemma artin_const_of_right_mul {I α : Type*} {m : I → I → ℕ}
    (f : ArtinGroup m → α)
    (hstep : ∀ (g : ArtinGroup m) (i : I), f (g * PresentedGroup.of i) = f g) :
    ∀ g : ArtinGroup m, f g = f 1 := by
  have hinv : ∀ (g : ArtinGroup m) (i : I), f (g * (PresentedGroup.of i)⁻¹) = f g := by
    intro g i
    rw [← hstep (g * (PresentedGroup.of i)⁻¹) i, mul_assoc, inv_mul_cancel, mul_one]
  let mk : FreeGroup I →* ArtinGroup m := FreeGroup.lift (PresentedGroup.of (rels := artinRels m))
  have hmk_eq : ∀ w : FreeGroup I,
      QuotientGroup.mk' (Subgroup.normalClosure (artinRels m)) w = mk w := by
    intro w
    congr 1
    apply FreeGroup.ext_hom
    intro x
    exact (fg_lift_of (PresentedGroup.of (rels := artinRels m)) x).symm
  have hmain : ∀ (w : FreeGroup I) (p : ArtinGroup m), f (p * mk w) = f p := by
    intro w
    induction w using FreeGroup.induction_on with
    | C1 => intro p; simp
    | of i =>
      intro p
      rw [show mk (FreeGroup.of i) = PresentedGroup.of i from fg_lift_of _ i]
      exact hstep p i
    | inv_of i =>
      intro p
      rw [map_inv, show mk (FreeGroup.of i) = PresentedGroup.of i from fg_lift_of _ i]
      exact hinv p i
    | mul x y ihx ihy =>
      intro p
      rw [map_mul, ← mul_assoc, ihy, ihx]
  intro g
  refine Quotient.inductionOn g fun w => ?_
  change f (QuotientGroup.mk' (Subgroup.normalClosure (artinRels m)) w) = f 1
  rw [hmk_eq w, ← one_mul (mk w)]
  exact hmain w 1

private lemma pure_fixes_vertex_of_gen_sq_conj {I V : Type*} {m : I → I → ℕ}
    [MulAction (PureArtinGroup m) V] {v : V}
    (hgen : ∀ (c : ArtinGroup m) (i : I),
      (⟨c * (PresentedGroup.of i * PresentedGroup.of i) * c⁻¹,
        (MonoidHom.normal_ker (artinToCoxeter m)).conj_mem _ (of_sq_mem_pure m i) c⟩ :
        PureArtinGroup m) • v = v) :
    ∀ p : PureArtinGroup m, p • v = v := by
  let H : Subgroup (ArtinGroup m) :=
    { carrier := { x | ∀ c : ArtinGroup m,
        ∃ hx : c * x * c⁻¹ ∈ (artinToCoxeter m).ker,
          (⟨c * x * c⁻¹, hx⟩ : PureArtinGroup m) • v = v }
      one_mem' := fun c => ⟨by simp, by
        have h1 : (⟨c * 1 * c⁻¹, by simp⟩ : PureArtinGroup m) = 1 :=
          Subtype.ext (by simp)
        rw [h1, one_smul]⟩
      mul_mem' := fun {x y} hx hy c => by
        obtain ⟨hxP, hxv⟩ := hx c
        obtain ⟨hyP, hyv⟩ := hy c
        have hxy_eq : c * (x * y) * c⁻¹ = (c * x * c⁻¹) * (c * y * c⁻¹) := by group
        have hxyP : c * (x * y) * c⁻¹ ∈ (artinToCoxeter m).ker := by
          rw [hxy_eq]; exact (artinToCoxeter m).ker.mul_mem hxP hyP
        refine ⟨hxyP, ?_⟩
        have hsub : (⟨c * (x * y) * c⁻¹, hxyP⟩ : PureArtinGroup m) =
            ⟨c * x * c⁻¹, hxP⟩ * ⟨c * y * c⁻¹, hyP⟩ := Subtype.ext hxy_eq
        rw [hsub, mul_smul, hyv, hxv]
      inv_mem' := fun {x} hx c => by
        obtain ⟨hxP, hxv⟩ := hx c
        have hxi_eq : c * x⁻¹ * c⁻¹ = (c * x * c⁻¹)⁻¹ := by group
        have hxiP : c * x⁻¹ * c⁻¹ ∈ (artinToCoxeter m).ker := by
          rw [hxi_eq]; exact (artinToCoxeter m).ker.inv_mem hxP
        refine ⟨hxiP, ?_⟩
        have hsub : (⟨c * x⁻¹ * c⁻¹, hxiP⟩ : PureArtinGroup m) =
            (⟨c * x * c⁻¹, hxP⟩ : PureArtinGroup m)⁻¹ := Subtype.ext hxi_eq
        rw [hsub]
        exact inv_smul_eq_iff.mpr hxv.symm }
  have hH_norm : H.Normal :=
    ⟨fun x hx g c => by
      obtain ⟨hP, hv⟩ := hx (c * g)
      have heq : c * (g * x * g⁻¹) * c⁻¹ = (c * g) * x * (c * g)⁻¹ := by group
      refine ⟨heq.symm ▸ hP, ?_⟩
      have hsub : (⟨c * (g * x * g⁻¹) * c⁻¹, heq.symm ▸ hP⟩ : PureArtinGroup m) =
          ⟨(c * g) * x * (c * g)⁻¹, hP⟩ := Subtype.ext heq
      rw [hsub]; exact hv⟩
  have hle : (artinToCoxeter m).ker ≤ H := by
    rw [pure_eq_normalClosure_sq m]
    exact @Subgroup.normalClosure_le_normal _ _ _ H hH_norm (fun y hy c => by
      rcases hy with ⟨i, rfl⟩
      exact ⟨_, hgen c i⟩)
  intro p
  obtain ⟨hP, hv⟩ := hle p.2 1
  have hp_eq : p = ⟨1 * (p : ArtinGroup m) * 1⁻¹, hP⟩ := Subtype.ext (by simp)
  rw [hp_eq]; exact hv

private lemma subdiv_global_fix_contra {G V : Type} [Group G] {T : SimpleGraph V} [MulAction G V]
    (hact : ∀ (g : G) (u v : V), T.Adj u v → T.Adj (g • u) (g • v))
    (hnofix : ¬ ∃ v : V, ∀ g : G, g • v = v)
    (hedge : ∀ u v : V, T.Adj u v →
      NoZ2OrAbelian (MulAction.stabilizer G u ⊓ MulAction.stabilizer G v))
    (w : V ⊕ T.edgeSet)
    (hw : letI := subdivAction hact; ∀ g : G, g • w = w)
    {x y u v : G} (hz2 : Z2Indep x y) (hw3 : w3 u v ≠ 1) : False := by
  letI := subdivAction hact
  cases w with
  | inl v₀ =>
    apply hnofix
    refine ⟨v₀, fun g => ?_⟩
    exact Sum.inl.inj (hw g)
  | inr e =>
    obtain ⟨u₀, v₀, hadj, hsq, hcommE⟩ := subdivAction_inr_index2 hact e
    exact not_index2_noZ2OrAbelian hsq hcommE (hedge u₀ v₀ hadj)
      (hw x) (hw y) (hw u) (hw v) hz2 hw3

private lemma noZ2OrAbelian_of_free_or_abelian {G : Type} [Group G] {S : Subgroup G}
    (h : OMA.S_mo_123843.IsFreeGroup (↥S) ∨ IsAbelianGroup (↥S)) : NoZ2OrAbelian S := by
  rcases h with ⟨α, ⟨e⟩⟩ | hab
  · exact noZ2OrAbelian_of_free e
  · exact noZ2OrAbelian_of_abelian hab

/-- Disproof of Part 1: `PBH_3` admits no action on any tree with free or abelian vertex
stabilizers. -/
private lemma not_hasFreeOrAbelianVertexStabs_PBH3 :
    ¬ HasFreeOrAbelianVertexStabs PBH3 := by
  rintro ⟨V, T, hMA, ⟨hT, hact⟩, hvstab⟩
  letI := hMA
  letI := subdivAction hact
  have hST : (subdiv T).IsTree := subdiv_isTree hT
  have hSact := subdivAction_adj hact
  have hSnoinv := subdivAction_no_inversion hact
  have hSedge : ∀ a b : V ⊕ T.edgeSet, (subdiv T).Adj a b →
      NoZ2OrAbelian (MulAction.stabilizer PBH3 a ⊓ MulAction.stabilizer PBH3 b) := by
    intro a b hab
    obtain ⟨u, _, _, hle⟩ := subdivAction_edge_stab_le hact hab
    exact noZ2OrAbelian_mono (hle.trans inf_le_left) (noZ2OrAbelian_of_free_or_abelian (hvstab u))
  let a : Fin 3 → ArtinGroup coxeterH3 := PresentedGroup.of
  have h02 : a 0 * a 2 = a 2 * a 0 := artin_rel2 (by decide) rfl
  have h01 : a 0 * a 1 * a 0 = a 1 * a 0 * a 1 := artin_rel3 (by decide) rfl
  obtain ⟨_, htri01, hconj01, _⟩ := braid3_identities h01
  obtain ⟨hz0, hz1⟩ := h3_z01_comm_01
  have hD0 : a 0 * (a 0 * a 1 * a 2) ^ 5 = (a 0 * a 1 * a 2) ^ 5 * a 0 := h3_a0_comm_D3
  have hD1 : a 1 * (a 0 * a 1 * a 2) ^ 5 = (a 0 * a 1 * a 2) ^ 5 * a 1 := h3_a1_comm_D3
  have hD2 : a 2 * (a 0 * a 1 * a 2) ^ 5 = (a 0 * a 1 * a 2) ^ 5 * a 2 := h3_a2_comm_D3
  have hD3sq_eq : (a 0 * a 1 * a 2) ^ 10 =
      (a 0 * a 1 * a 2) ^ 5 * (a 0 * a 1 * a 2) ^ 5 := by rw [← pow_add]
  have hDsq0 : a 0 * (a 0 * a 1 * a 2) ^ 10 = (a 0 * a 1 * a 2) ^ 10 * a 0 := by
    rw [hD3sq_eq]; exact comm_sq_right hD0
  have hDsq1 : a 1 * (a 0 * a 1 * a 2) ^ 10 = (a 0 * a 1 * a 2) ^ 10 * a 1 := by
    rw [hD3sq_eq]; exact comm_sq_right hD1
  have hDsq2 : a 2 * (a 0 * a 1 * a 2) ^ 10 = (a 0 * a 1 * a 2) ^ 10 * a 2 := by
    rw [hD3sq_eq]; exact comm_sq_right hD2
  have hDsq_a0 : (a 0 * a 1 * a 2) ^ 10 * (a 0 * a 0) = (a 0 * a 0) * (a 0 * a 1 * a 2) ^ 10 :=
    comm_sq_right hDsq0.symm
  have hDsq_a2 : (a 0 * a 1 * a 2) ^ 10 * (a 2 * a 2) = (a 2 * a 2) * (a 0 * a 1 * a 2) ^ 10 :=
    comm_sq_right hDsq2.symm
  have hDsq_z01 : (a 0 * a 1 * a 2) ^ 10 * (a 0 * a 1) ^ 3 =
      (a 0 * a 1) ^ 3 * (a 0 * a 1 * a 2) ^ 10 :=
    comm_pow_right (comm_mul_right hDsq0.symm hDsq1.symm) 3
  have ha0_a2 : (a 0 * a 0) * (a 2 * a 2) = (a 2 * a 2) * (a 0 * a 0) :=
    comm_sq_right (comm_sq_left h02)
  have hz_a0 : (a 0 * a 1) ^ 3 * (a 0 * a 0) = (a 0 * a 0) * (a 0 * a 1) ^ 3 :=
    comm_sq_right hz0.symm
  have hz_a1 : (a 0 * a 1) ^ 3 * (a 1 * a 1) = (a 1 * a 1) * (a 0 * a 1) ^ 3 :=
    comm_sq_right hz1.symm
  have hz_a02 : (a 0 * a 1) ^ 3 * (a 1 * (a 0 * a 0) * (a 1)⁻¹) =
      (a 1 * (a 0 * a 0) * (a 1)⁻¹) * (a 0 * a 1) ^ 3 :=
    comm_conj_right hz1.symm hz_a0
  -- Pure membership
  have hp0 : a 0 * a 0 ∈ (artinToCoxeter coxeterH3).ker := of_sq_mem_pure coxeterH3 0
  have hp1 : a 1 * a 1 ∈ (artinToCoxeter coxeterH3).ker := of_sq_mem_pure coxeterH3 1
  have hp2 : a 2 * a 2 ∈ (artinToCoxeter coxeterH3).ker := of_sq_mem_pure coxeterH3 2
  have hp02 : a 1 * (a 0 * a 0) * (a 1)⁻¹ ∈ (artinToCoxeter coxeterH3).ker :=
    (MonoidHom.normal_ker (artinToCoxeter coxeterH3)).conj_mem _ hp0 (a 1)
  have hpz : (a 0 * a 1) ^ 3 ∈ (artinToCoxeter coxeterH3).ker := by
    rw [← htri01]
    exact (artinToCoxeter coxeterH3).ker.mul_mem
      ((artinToCoxeter coxeterH3).ker.mul_mem hp0 hp02) hp1
  have hpD : (a 0 * a 1 * a 2) ^ 10 ∈ (artinToCoxeter coxeterH3).ker := h3_D3_sq_pure
  -- Winding + Hecke witnesses
  obtain ⟨hp_a0, hp_a2, hp_z, hp_D, hv00, hv01, hv02, hv22, hv21, hvz1, hvz2, hvD1, hvD2⟩ :=
    h3_wind_evals
  obtain ⟨hw_za2, hw_01, hnc_01⟩ := h3_hecke_evals
  have hZ3_02D : Z3Indep (a 0 * a 0) (a 2 * a 2) ((a 0 * a 1 * a 2) ^ 10) :=
    z3Indep_of_wind_tri h3WindHom ha0_a2 hDsq_a0.symm hDsq_a2.symm hp_a0 hp_a2 hp_D
      (i := 0) (j := 2) (k := 1) hv00 hv02 hv01 hv22 hv21 hvD1
  have hZ3_0zD : Z3Indep (a 0 * a 0) ((a 0 * a 1) ^ 3) ((a 0 * a 1 * a 2) ^ 10) :=
    z3Indep_of_wind_tri h3WindHom hz_a0.symm hDsq_a0.symm hDsq_z01.symm hp_a0 hp_z hp_D
      (i := 0) (j := 1) (k := 2) hv00 hv01 hv02 hvz1 hvz2 hvD2
  have hw3_za2 : w3 ((a 0 * a 1) ^ 3) (a 2 * a 2) ≠ 1 := w3_ne_one_of_hom h3HeckeHom hw_za2
  have hw3_01 : w3 (a 0 * a 0) (a 1 * a 1) ≠ 1 := w3_ne_one_of_hom h3HeckeHom hw_01
  have hnc_01' : (a 0 * a 0) * (a 1 * a 1) ≠ (a 1 * a 1) * (a 0 * a 0) :=
    noncomm_of_hom h3HeckeHom hnc_01
  -- Ellipticity of `a0^2`, `a1^2`, `a1 a0^2 a1⁻¹`, `z01`
  have hell_a0_conj : ∀ c : ArtinGroup coxeterH3,
      ∃ p : V ⊕ T.edgeSet,
        (⟨c * (a 0 * a 0) * c⁻¹,
          (MonoidHom.normal_ker (artinToCoxeter coxeterH3)).conj_mem _ hp0 c⟩ : PBH3) • p = p :=
    conj_elliptic_of_centralizer hST hSact hSnoinv hSedge
      hp0 hp0 hp2 hpD hpz hp2 rfl ha0_a2.symm hDsq_a0 hZ3_02D hz_a0 ha0_a2.symm hw3_za2
  let p0 : PBH3 := ⟨a 0 * a 0, hp0⟩
  let p1 : PBH3 := ⟨a 1 * a 1, hp1⟩
  let p02 : PBH3 := ⟨a 1 * (a 0 * a 0) * (a 1)⁻¹, hp02⟩
  let pz : PBH3 := ⟨(a 0 * a 1) ^ 3, hpz⟩
  have he0 : ∃ w : V ⊕ T.edgeSet, p0 • w = w := by
    obtain ⟨w, hw⟩ := hell_a0_conj 1
    exact ⟨w, by rwa [show p0 = ⟨1 * (a 0 * a 0) * 1⁻¹, _⟩ from Subtype.ext (by simp [p0])]⟩
  have he02 : ∃ w : V ⊕ T.edgeSet, p02 • w = w := hell_a0_conj (a 1)
  have he1 : ∃ w : V ⊕ T.edgeSet, p1 • w = w := by
    obtain ⟨w, hw⟩ := hell_a0_conj (a 0 * a 1)
    exact ⟨w, by rwa [show p1 = ⟨(a 0 * a 1) * (a 0 * a 0) * (a 0 * a 1)⁻¹, _⟩ from
      Subtype.ext hconj01.symm]⟩
  have hez : ∃ w : V ⊕ T.edgeSet, pz • w = w :=
    elliptic_of_centralizer hST hSact hSnoinv hSedge
      (x := p0) (y := pz) (z := ⟨(a 0 * a 1 * a 2) ^ 10, hpD⟩) (u := p0) (v := p1)
      (Subtype.ext hz_a0.symm) rfl (Subtype.ext hDsq_z01) (z3Indep_subtype hZ3_0zD)
      (Subtype.ext hz_a0.symm) (Subtype.ext hz_a1.symm) (w3_ne_one_subtype hw3_01)
  -- Common fixed vertex of `{p0, p1, pz}` on `subdiv T`
  have htri := triangle_pairwise_fix hST hSact he0 he02 he1 hez
    (Subtype.ext htri01) (Subtype.ext hz_a0) (Subtype.ext hz_a02) (Subtype.ext hz_a1)
  have hpw_0z : ∃ w : V ⊕ T.edgeSet, p0 • w = w ∧ pz • w = w :=
    commuting_elliptic_inter hST hSact (Subtype.ext hz_a0.symm) he0 hez
  have hpw_1z : ∃ w : V ⊕ T.edgeSet, p1 • w = w ∧ pz • w = w :=
    commuting_elliptic_inter hST hSact (Subtype.ext hz_a1.symm) he1 hez
  obtain ⟨w, ⟨hw0, hw1⟩, hwz⟩ := helly_three hST
    (isConvex_fix hST hSact p0) (isConvex_fix hST hSact p1) (isConvex_fix hST hSact pz)
    hpw_1z (by obtain ⟨x, h1, h2⟩ := hpw_0z; exact ⟨x, h2, h1⟩) htri.2.2
  have hZ2_0z : Z2Indep p0 pz := z2Indep_subtype (z2Indep_of_z3Indep_12 hZ3_0zD)
  cases w with
  | inl v₀ =>
    have hv0 : p0 ∈ MulAction.stabilizer PBH3 v₀ := Sum.inl.inj hw0
    have hv1 : p1 ∈ MulAction.stabilizer PBH3 v₀ := Sum.inl.inj hw1
    have hvz : pz ∈ MulAction.stabilizer PBH3 v₀ := Sum.inl.inj hwz
    exact not_noZ2OrAbelian_of_z2_and_noncomm hv0 hvz hv0 hv1 hZ2_0z (noncomm_subtype hnc_01')
      (noZ2OrAbelian_of_free_or_abelian (hvstab v₀))
  | inr e =>
    obtain ⟨u₀, v₀, _, hsq, hcommE⟩ := subdivAction_inr_index2 hact e
    have hE : NoZ2OrAbelian (MulAction.stabilizer PBH3 u₀ ⊓ MulAction.stabilizer PBH3 v₀) :=
      noZ2OrAbelian_mono inf_le_left (noZ2OrAbelian_of_free_or_abelian (hvstab u₀))
    exact not_index2_noZ2OrAbelian hsq hcommE hE hw0 hwz hw0 hw1 hZ2_0z
      (w3_ne_one_subtype hw3_01)

/-- Disproof of Part 2: `PBH_4` admits no nontrivial action on any tree with free or abelian
pointwise edge stabilizers. -/
private lemma not_hasNontrivialFreeOrAbelianEdgeStabs_PBH4 :
    ¬ HasNontrivialFreeOrAbelianEdgeStabs PBH4 := by
  rintro ⟨V, T, hMA, ⟨hT, hact⟩, hnofix, hestab⟩
  letI := hMA
  have hedge : ∀ u v : V, T.Adj u v →
      NoZ2OrAbelian (MulAction.stabilizer PBH4 u ⊓ MulAction.stabilizer PBH4 v) :=
    fun u v huv => noZ2OrAbelian_of_free_or_abelian (hestab u v huv)
  letI := subdivAction hact
  have hST : (subdiv T).IsTree := subdiv_isTree hT
  have hSact := subdivAction_adj hact
  have hSnoinv := subdivAction_no_inversion hact
  have hSedge : ∀ a b : V ⊕ T.edgeSet, (subdiv T).Adj a b →
      NoZ2OrAbelian (MulAction.stabilizer PBH4 a ⊓ MulAction.stabilizer PBH4 b) := by
    intro a b hab
    obtain ⟨u, v, huv, hle⟩ := subdivAction_edge_stab_le hact hab
    exact noZ2OrAbelian_mono hle (hedge u v huv)
  let a : Fin 4 → ArtinGroup coxeterH4 := PresentedGroup.of
  have h01_5 : a 0 * a 1 * a 0 * a 1 * a 0 = a 1 * a 0 * a 1 * a 0 * a 1 :=
    artin_rel5 (by decide) rfl
  have h02 : a 0 * a 2 = a 2 * a 0 := artin_rel2 (by decide) rfl
  have h03 : a 0 * a 3 = a 3 * a 0 := artin_rel2 (by decide) rfl
  have h13 : a 1 * a 3 = a 3 * a 1 := artin_rel2 (by decide) rfl
  have h12 : a 1 * a 2 * a 1 = a 2 * a 1 * a 2 := artin_rel3 (by decide) rfl
  have h23 : a 2 * a 3 * a 2 = a 3 * a 2 * a 3 := artin_rel3 (by decide) rfl
  have hp1 : a 1 * a 1 ∈ (artinToCoxeter coxeterH4).ker := of_sq_mem_pure coxeterH4 1
  have hp2 : a 2 * a 2 ∈ (artinToCoxeter coxeterH4).ker := of_sq_mem_pure coxeterH4 2
  have hp3 : a 3 * a 3 ∈ (artinToCoxeter coxeterH4).ker := of_sq_mem_pure coxeterH4 3
  have hpD : (a 1 * a 2 * a 3) ^ 4 ∈ (artinToCoxeter coxeterH4).ker :=
    b4_D4sq_mem_pure h13 h12 h23
  obtain ⟨hD1, hD2, hD3⟩ := b4_D4sq_comm h13 h12 h23
  obtain ⟨hz1, _⟩ := braid3_z_comm h12
  have hA1_A3 : (a 1 * a 1) * (a 3 * a 3) = (a 3 * a 3) * (a 1 * a 1) :=
    comm_sq_right (comm_sq_left h13)
  have hA1_D : (a 1 * a 1) * (a 1 * a 2 * a 3) ^ 4 = (a 1 * a 2 * a 3) ^ 4 * (a 1 * a 1) :=
    comm_sq_left hD1
  have hA3_D : (a 3 * a 3) * (a 1 * a 2 * a 3) ^ 4 = (a 1 * a 2 * a 3) ^ 4 * (a 3 * a 3) :=
    comm_sq_left hD3
  have hA1_z : (a 1 * a 1) * (a 1 * a 2) ^ 3 = (a 1 * a 2) ^ 3 * (a 1 * a 1) :=
    comm_sq_left hz1
  have hz_D : (a 1 * a 2) ^ 3 * (a 1 * a 2 * a 3) ^ 4 =
      (a 1 * a 2 * a 3) ^ 4 * (a 1 * a 2) ^ 3 :=
    comm_pow_left (comm_mul_left hD1 hD2) 3
  obtain ⟨hp_A01, hp_A23, hp_z, hp_D, hv11, hv12, hv13, hv33, hv32, hvz2, hvz3, hvD2, hvD3⟩ :=
    h4_wind_evals
  obtain ⟨hw_za3, hw_12, hnc_12⟩ := h4_hecke_evals
  have hZ3_A01 : Z3Indep (a 1 * a 1) (a 3 * a 3) ((a 1 * a 2 * a 3) ^ 4) :=
    z3Indep_of_wind_tri h4WindHom hA1_A3 hA1_D hA3_D hp_A01 hp_A23 hp_D
      (i := 1) (j := 3) (k := 2) hv11 hv13 hv12 hv33 hv32 hvD2
  have hZ3_z012 : Z3Indep (a 1 * a 1) ((a 1 * a 2) ^ 3) ((a 1 * a 2 * a 3) ^ 4) :=
    z3Indep_of_wind_tri h4WindHom hA1_z hA1_D hz_D hp_A01 hp_z hp_D
      (i := 1) (j := 2) (k := 3) hv11 hv12 hv13 hvz2 hvz3 hvD3
  have hw3_A01 : w3 ((a 1 * a 2) ^ 3) (a 3 * a 3) ≠ 1 := w3_ne_one_of_hom h4HeckeHom hw_za3
  have hw3_z012 : w3 (a 1 * a 1) (a 2 * a 2) ≠ 1 := w3_ne_one_of_hom h4HeckeHom hw_12
  have hnc_01 : (a 1 * a 1) * (a 2 * a 2) ≠ (a 2 * a 2) * (a 1 * a 1) :=
    noncomm_of_hom h4HeckeHom hnc_12
  obtain ⟨f, hf_fix, _, hf_uniq23, hf_mul⟩ :=
    b4_conj_family hST hSact hSnoinv hSedge h13 h12 h23 hp1 hp2 hp3 hpD
      hZ3_A01 hZ3_z012 hw3_A01 hw3_z012 hnc_01
  have hf_mul0 : ∀ g : ArtinGroup coxeterH4, f (g * a 0) = f g := by
    intro g
    symm
    apply hf_uniq23 (g * a 0) (f g)
    intro p hp
    apply hf_fix g p
    rcases hp with h | h | h
    · exact Or.inr (Or.inl (by
        calc (p : ArtinGroup coxeterH4) = g * (a 0 * (a 2 * a 2) * (a 0)⁻¹) * g⁻¹ := by
              rw [h]; group
          _ = g * (a 2 * a 2) * g⁻¹ := by rw [comm_sq_right h02]; group))
    · exact Or.inr (Or.inr (Or.inl (by
        calc (p : ArtinGroup coxeterH4) = g * (a 0 * (a 3 * a 3) * (a 0)⁻¹) * g⁻¹ := by
              rw [h]; group
          _ = g * (a 3 * a 3) * g⁻¹ := by rw [comm_sq_right h03]; group)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by
        have hcz : a 0 * (a 2 * a 3) ^ 3 = (a 2 * a 3) ^ 3 * a 0 :=
          comm_pow_right (comm_mul_right h02 h03) 3
        calc (p : ArtinGroup coxeterH4) = g * (a 0 * (a 2 * a 3) ^ 3 * (a 0)⁻¹) * g⁻¹ := by
              rw [h]; group
          _ = g * (a 2 * a 3) ^ 3 * g⁻¹ := by rw [hcz]; group))))
  have hf_const : ∀ g : ArtinGroup coxeterH4, f g = f 1 :=
    artin_const_of_right_mul f (fun g i => by
      fin_cases i
      · exact hf_mul0 g
      · exact (hf_mul g).1
      · exact (hf_mul g).2.1
      · exact (hf_mul g).2.2)
  have hconj01_5 : (a 0 * a 1 * a 0 * a 1)⁻¹ * (a 1 * a 1) * (a 0 * a 1 * a 0 * a 1) =
      a 0 * a 0 := by
    have hstep : a 1 * (a 0 * a 1 * a 0 * a 1) = (a 0 * a 1 * a 0 * a 1) * a 0 := by
      simpa [mul_assoc] using h01_5.symm
    calc (a 0 * a 1 * a 0 * a 1)⁻¹ * (a 1 * a 1) * (a 0 * a 1 * a 0 * a 1)
        = (a 0 * a 1 * a 0 * a 1)⁻¹ * (a 1 * (a 1 * (a 0 * a 1 * a 0 * a 1))) := by group
      _ = (a 0 * a 1 * a 0 * a 1)⁻¹ * (a 1 * ((a 0 * a 1 * a 0 * a 1) * a 0)) := by rw [hstep]
      _ = (a 0 * a 1 * a 0 * a 1)⁻¹ * ((a 1 * (a 0 * a 1 * a 0 * a 1)) * a 0) := by group
      _ = (a 0 * a 1 * a 0 * a 1)⁻¹ * ((a 0 * a 1 * a 0 * a 1) * a 0 * a 0) := by rw [hstep]
      _ = a 0 * a 0 := by group
  have hall_fix : ∀ p : PBH4, p • f 1 = f 1 :=
    pure_fixes_vertex_of_gen_sq_conj (v := f 1) (fun c i => by
      fin_cases i
      · have heq : c * (a 0 * a 0) * c⁻¹ =
            (c * (a 0 * a 1 * a 0 * a 1)⁻¹) * (a 1 * a 1) *
              (c * (a 0 * a 1 * a 0 * a 1)⁻¹)⁻¹ := by
          rw [← hconj01_5]; group
        rw [← hf_const (c * (a 0 * a 1 * a 0 * a 1)⁻¹)]
        exact hf_fix _ _ (Or.inl heq)
      · rw [← hf_const c]; exact hf_fix c _ (Or.inl rfl)
      · rw [← hf_const c]; exact hf_fix c _ (Or.inr (Or.inl rfl))
      · rw [← hf_const c]; exact hf_fix c _ (Or.inr (Or.inr (Or.inl rfl))))
  exact subdiv_global_fix_contra hact hnofix hedge (f 1) hall_fix
    (x := ⟨a 1 * a 1, hp1⟩) (y := ⟨a 3 * a 3, hp3⟩)
    (u := ⟨a 1 * a 1, hp1⟩) (v := ⟨a 2 * a 2, hp2⟩)
    (z2Indep_subtype (z2Indep_of_z3Indep_12 hZ3_A01)) (w3_ne_one_subtype hw3_z012)

/-- Helper: given any `B_4` triple `(i0, i1, i2)` in `coxeterD n` mapped by a homomorphism
`φ : ArtinGroup (coxeterD n) →* ArtinGroup (coxeterA n)` to `(b_k, b_{k+1}, b_{k+2})`,
build the conjugated fixed-vertex family on `subdiv T`. -/
private lemma d_triple_family
    {V : Type} {n k : ℕ} (hk : k + 3 < n)
    {T : SimpleGraph V} [MulAction (PBD n) V]
    (hT : T.IsTree)
    (hact : ∀ (g : PBD n) (u v : V), T.Adj u v → T.Adj (g • u) (g • v))
    (hedge : ∀ u v : V, T.Adj u v →
      NoZ2OrAbelian (MulAction.stabilizer (PBD n) u ⊓ MulAction.stabilizer (PBD n) v))
    (φ : ArtinGroup (coxeterD n) →* ArtinGroup (coxeterA n))
    (i0 i1 i2 : Fin n)
    (h02 : (PresentedGroup.of (rels := artinRels (coxeterD n)) i0) * PresentedGroup.of i2 =
      PresentedGroup.of i2 * PresentedGroup.of i0)
    (h01 : (PresentedGroup.of (rels := artinRels (coxeterD n)) i0) * PresentedGroup.of i1 *
      PresentedGroup.of i0 = PresentedGroup.of i1 * PresentedGroup.of i0 * PresentedGroup.of i1)
    (h12 : (PresentedGroup.of (rels := artinRels (coxeterD n)) i1) * PresentedGroup.of i2 *
      PresentedGroup.of i1 = PresentedGroup.of i2 * PresentedGroup.of i1 * PresentedGroup.of i2)
    (hφ0 : φ (PresentedGroup.of i0) = PresentedGroup.of ⟨k, by omega⟩)
    (hφ1 : φ (PresentedGroup.of i1) = PresentedGroup.of ⟨k + 1, by omega⟩)
    (hφ2 : φ (PresentedGroup.of i2) = PresentedGroup.of ⟨k + 2, by omega⟩) :
    letI := subdivAction hact
    let a : Fin n → ArtinGroup (coxeterD n) := PresentedGroup.of
    ∃ f : ArtinGroup (coxeterD n) → V ⊕ T.edgeSet,
      (∀ (g : ArtinGroup (coxeterD n)) (p : PBD n),
        ((p : ArtinGroup (coxeterD n)) = g * (a i0 * a i0) * g⁻¹ ∨
         (p : ArtinGroup (coxeterD n)) = g * (a i1 * a i1) * g⁻¹ ∨
         (p : ArtinGroup (coxeterD n)) = g * (a i2 * a i2) * g⁻¹ ∨
         (p : ArtinGroup (coxeterD n)) = g * ((a i0 * a i1) ^ 3) * g⁻¹ ∨
         (p : ArtinGroup (coxeterD n)) = g * ((a i1 * a i2) ^ 3) * g⁻¹) → p • f g = f g) ∧
      (∀ (g : ArtinGroup (coxeterD n)) (v' : V ⊕ T.edgeSet),
        (∀ p : PBD n, ((p : ArtinGroup (coxeterD n)) = g * (a i0 * a i0) * g⁻¹ ∨
          (p : ArtinGroup (coxeterD n)) = g * (a i1 * a i1) * g⁻¹ ∨
          (p : ArtinGroup (coxeterD n)) = g * ((a i0 * a i1) ^ 3) * g⁻¹) →
          p • v' = v') → v' = f g) ∧
      (∀ (g : ArtinGroup (coxeterD n)) (v' : V ⊕ T.edgeSet),
        (∀ p : PBD n, ((p : ArtinGroup (coxeterD n)) = g * (a i1 * a i1) * g⁻¹ ∨
          (p : ArtinGroup (coxeterD n)) = g * (a i2 * a i2) * g⁻¹ ∨
          (p : ArtinGroup (coxeterD n)) = g * ((a i1 * a i2) ^ 3) * g⁻¹) →
          p • v' = v') → v' = f g) ∧
      (∀ g : ArtinGroup (coxeterD n),
        f (g * a i0) = f g ∧ f (g * a i1) = f g ∧ f (g * a i2) = f g) ∧
      Z2Indep (a i0 * a i0) (a i2 * a i2) ∧
      w3 (a i0 * a i0) (a i1 * a i1) ≠ 1 := by
  letI := subdivAction hact
  intro a
  have hST : (subdiv T).IsTree := subdiv_isTree hT
  have hSact := subdivAction_adj hact
  have hSnoinv := subdivAction_no_inversion hact
  have hSedge : ∀ u v : V ⊕ T.edgeSet, (subdiv T).Adj u v →
      NoZ2OrAbelian (MulAction.stabilizer (PBD n) u ⊓ MulAction.stabilizer (PBD n) v) := by
    intro u v huv
    obtain ⟨x, y, hxy, hle⟩ := subdivAction_edge_stab_le hact huv
    exact noZ2OrAbelian_mono hle (hedge x y hxy)
  have hp0 : a i0 * a i0 ∈ (artinToCoxeter (coxeterD n)).ker := of_sq_mem_pure _ i0
  have hp1 : a i1 * a i1 ∈ (artinToCoxeter (coxeterD n)).ker := of_sq_mem_pure _ i1
  have hp2 : a i2 * a i2 ∈ (artinToCoxeter (coxeterD n)).ker := of_sq_mem_pure _ i2
  have hpD : (a i0 * a i1 * a i2) ^ 4 ∈ (artinToCoxeter (coxeterD n)).ker :=
    b4_D4sq_mem_pure h02 h01 h12
  obtain ⟨hD0, hD1, hD2⟩ := b4_D4sq_comm h02 h01 h12
  obtain ⟨hz0, _⟩ := braid3_z_comm h01
  have hA0_A2 : (a i0 * a i0) * (a i2 * a i2) = (a i2 * a i2) * (a i0 * a i0) :=
    comm_sq_right (comm_sq_left h02)
  have hA0_D : (a i0 * a i0) * (a i0 * a i1 * a i2) ^ 4 =
      (a i0 * a i1 * a i2) ^ 4 * (a i0 * a i0) := comm_sq_left hD0
  have hA2_D : (a i2 * a i2) * (a i0 * a i1 * a i2) ^ 4 =
      (a i0 * a i1 * a i2) ^ 4 * (a i2 * a i2) := comm_sq_left hD2
  have hA0_z : (a i0 * a i0) * (a i0 * a i1) ^ 3 = (a i0 * a i1) ^ 3 * (a i0 * a i0) :=
    comm_sq_left hz0
  have hz_D : (a i0 * a i1) ^ 3 * (a i0 * a i1 * a i2) ^ 4 =
      (a i0 * a i1 * a i2) ^ 4 * (a i0 * a i1) ^ 3 :=
    comm_pow_left (comm_mul_left hD0 hD1) 3
  obtain ⟨hp_A01, hp_A23, hp_z, hp_D, hv00, hv01, hv02, hv22, hv21, hvz1, hvz2, hvD1, hvD2⟩ :=
    a_triple_wind_evals n k hk
  obtain ⟨hw_za2, hw_01, hnc_01⟩ := a_triple_burau_evals n k hk
  let ψW := (aWindHom n).comp φ
  let ψB := (aBurauHom n).comp φ
  have hψW0 : ψW (a i0 * a i0) = aWindHom n (PresentedGroup.of ⟨k, by omega⟩ *
      PresentedGroup.of ⟨k, by omega⟩) := by simp [ψW, a, hφ0]
  have hψW2 : ψW (a i2 * a i2) = aWindHom n (PresentedGroup.of ⟨k + 2, by omega⟩ *
      PresentedGroup.of ⟨k + 2, by omega⟩) := by simp [ψW, a, hφ2]
  have hψWz : ψW ((a i0 * a i1) ^ 3) = aWindHom n ((PresentedGroup.of ⟨k, by omega⟩ *
      PresentedGroup.of ⟨k + 1, by omega⟩) ^ 3) := by simp [ψW, a, hφ0, hφ1]
  have hψWD : ψW ((a i0 * a i1 * a i2) ^ 4) = aWindHom n ((PresentedGroup.of ⟨k, by omega⟩ *
      PresentedGroup.of ⟨k + 1, by omega⟩ * PresentedGroup.of ⟨k + 2, by omega⟩) ^ 4) := by
    simp [ψW, a, hφ0, hφ1, hφ2]
  have hZ3_A01 : Z3Indep (a i0 * a i0) (a i2 * a i2) ((a i0 * a i1 * a i2) ^ 4) :=
    z3Indep_of_wind_tri ψW hA0_A2 hA0_D hA2_D
      (by rw [hψW0]; exact hp_A01) (by rw [hψW2]; exact hp_A23) (by rw [hψWD]; exact hp_D)
      (by rw [hψW0]; exact hv00) (by rw [hψW0]; exact hv02) (by rw [hψW0]; exact hv01)
      (by rw [hψW2]; exact hv22) (by rw [hψW2]; exact hv21) (by rw [hψWD]; exact hvD1)
  have hZ3_z012 : Z3Indep (a i0 * a i0) ((a i0 * a i1) ^ 3) ((a i0 * a i1 * a i2) ^ 4) :=
    z3Indep_of_wind_tri ψW hA0_z hA0_D hz_D
      (by rw [hψW0]; exact hp_A01) (by rw [hψWz]; exact hp_z) (by rw [hψWD]; exact hp_D)
      (by rw [hψW0]; exact hv00) (by rw [hψW0]; exact hv01) (by rw [hψW0]; exact hv02)
      (by rw [hψWz]; exact hvz1) (by rw [hψWz]; exact hvz2) (by rw [hψWD]; exact hvD2)
  have hw3_A01 : w3 ((a i0 * a i1) ^ 3) (a i2 * a i2) ≠ 1 :=
    w3_ne_one_of_hom ψB (by simpa [ψB, a, hφ0, hφ1, hφ2] using hw_za2)
  have hw3_z012 : w3 (a i0 * a i0) (a i1 * a i1) ≠ 1 :=
    w3_ne_one_of_hom ψB (by simpa [ψB, a, hφ0, hφ1] using hw_01)
  have hnc_01' : (a i0 * a i0) * (a i1 * a i1) ≠ (a i1 * a i1) * (a i0 * a i0) :=
    noncomm_of_hom ψB (by simpa [ψB, a, hφ0, hφ1] using hnc_01)
  obtain ⟨f, hf1, hf2, hf3, hf4⟩ :=
    b4_conj_family hST hSact hSnoinv hSedge h02 h01 h12 hp0 hp1 hp2 hpD
      hZ3_A01 hZ3_z012 hw3_A01 hw3_z012 hnc_01'
  exact ⟨f, hf1, hf2, hf3, hf4, z2Indep_of_z3Indep_12 hZ3_A01, hw3_z012⟩

private lemma coxeterD_val (n : ℕ) (i j : Fin n) (hij : i ≠ j) :
    coxeterD n i j =
      if (i.val + 1 = j.val ∧ j.val + 1 < n) ∨ (j.val + 1 = i.val ∧ i.val + 1 < n) then 3
      else if (i.val + 3 = n ∧ j.val + 1 = n) ∨ (j.val + 3 = n ∧ i.val + 1 = n) then 3
      else 2 := by
  unfold coxeterD
  rw [if_neg hij]

private lemma coxeterD_chain_rel2 {n k : ℕ} (hk : k + 3 < n) :
    (PresentedGroup.of (rels := artinRels (coxeterD n)) ⟨k, by omega⟩) *
      PresentedGroup.of ⟨k + 2, by omega⟩ =
    PresentedGroup.of ⟨k + 2, by omega⟩ * PresentedGroup.of ⟨k, by omega⟩ :=
  artin_rel2 (by intro h; have := Fin.mk.inj h; omega) (by
    rw [coxeterD_val n ⟨k, by omega⟩ ⟨k + 2, by omega⟩ (by intro h; have := Fin.mk.inj h; omega)]
    have hi : (⟨k, by omega⟩ : Fin n).val = k := rfl
    have hj : (⟨k + 2, by omega⟩ : Fin n).val = k + 2 := rfl
    rw [hi, hj]
    split_ifs <;> first | rfl | omega)

private lemma coxeterD_chain_rel3 {n k : ℕ} (hk : k + 2 < n) :
    (PresentedGroup.of (rels := artinRels (coxeterD n)) ⟨k, by omega⟩) *
      PresentedGroup.of ⟨k + 1, by omega⟩ * PresentedGroup.of ⟨k, by omega⟩ =
    PresentedGroup.of ⟨k + 1, by omega⟩ * PresentedGroup.of ⟨k, by omega⟩ *
      PresentedGroup.of ⟨k + 1, by omega⟩ :=
  artin_rel3 (by intro h; have := Fin.mk.inj h; omega) (by
    rw [coxeterD_val n ⟨k, by omega⟩ ⟨k + 1, by omega⟩ (by intro h; have := Fin.mk.inj h; omega)]
    have hi : (⟨k, by omega⟩ : Fin n).val = k := rfl
    have hj : (⟨k + 1, by omega⟩ : Fin n).val = k + 1 := rfl
    rw [hi, hj]
    split_ifs <;> first | rfl | omega)

/-- Disproof of Part 3: for every `n ≥ 4`, `PBD_n` admits no nontrivial action on any tree with
free or abelian pointwise edge stabilizers. -/
private lemma not_hasNontrivialFreeOrAbelianEdgeStabs_PBD (n : ℕ) (hn : 4 ≤ n) :
    ¬ HasNontrivialFreeOrAbelianEdgeStabs (PBD n) := by
  rintro ⟨V, T, hMA, ⟨hT, hact⟩, hnofix, hestab⟩
  letI := hMA
  have hedge : ∀ u v : V, T.Adj u v →
      NoZ2OrAbelian (MulAction.stabilizer (PBD n) u ⊓ MulAction.stabilizer (PBD n) v) :=
    fun u v huv => noZ2OrAbelian_of_free_or_abelian (hestab u v huv)
  letI := subdivAction hact
  let a : Fin n → ArtinGroup (coxeterD n) := PresentedGroup.of
  by_cases hn4 : n = 4
  · subst hn4
    have h02 : a 0 * a 2 = a 2 * a 0 := artin_rel2 (by decide) rfl
    have h01 : a 0 * a 1 * a 0 = a 1 * a 0 * a 1 := artin_rel3 (by decide) rfl
    have h12 : a 1 * a 2 * a 1 = a 2 * a 1 * a 2 := artin_rel3 (by decide) rfl
    have h23 : a 2 * a 3 = a 3 * a 2 := artin_rel2 (by decide) rfl
    have h13 : a 1 * a 3 * a 1 = a 3 * a 1 * a 3 := artin_rel3 (by decide) rfl
    have h21 : a 2 * a 1 * a 2 = a 1 * a 2 * a 1 := h12.symm
    obtain ⟨f1, hf1_fix, _, _, hf1_mul, hZ2, hw3⟩ :=
      d_triple_family (n := 4) (k := 0) (by omega) hT hact hedge
        (foldD 4 (by omega)) 0 1 2 h02 h01 h12
        (artinHom_of _ _ _ 0) (artinHom_of _ _ _ 1) (artinHom_of _ _ _ 2)
    obtain ⟨f2, hf2_fix, hf2_u01, _, hf2_mul, _, _⟩ :=
      d_triple_family (n := 4) (k := 0) (by omega) hT hact hedge
        foldD4Alt 2 1 3 h23 h21 h13
        (artinHom_of _ _ _ 2) (artinHom_of _ _ _ 1) (artinHom_of _ _ _ 3)
    have hrev12 : (a 2 * a 1) ^ 3 = (a 1 * a 2) ^ 3 := (braid3_identities h12).2.2.2
    have hf12_eq : ∀ g : ArtinGroup (coxeterD 4), f1 g = f2 g := by
      intro g
      apply hf2_u01 g (f1 g)
      intro p hp
      apply hf1_fix g p
      rcases hp with h | h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by rwa [hrev12] at h))))
    have hf1_const : ∀ g : ArtinGroup (coxeterD 4), f1 g = f1 1 :=
      artin_const_of_right_mul f1 (fun g i => by
        fin_cases i
        · exact (hf1_mul g).1
        · exact (hf1_mul g).2.1
        · exact (hf1_mul g).2.2
        · change f1 (g * a 3) = f1 g
          rw [hf12_eq (g * a 3), (hf2_mul g).2.2, ← hf12_eq g])
    have hall_fix : ∀ p : PBD 4, p • f1 1 = f1 1 :=
      pure_fixes_vertex_of_gen_sq_conj (v := f1 1) (fun c i => by
        fin_cases i
        · rw [← hf1_const c]; exact hf1_fix c _ (Or.inl rfl)
        · rw [← hf1_const c]; exact hf1_fix c _ (Or.inr (Or.inl rfl))
        · rw [← hf1_const c]; exact hf1_fix c _ (Or.inr (Or.inr (Or.inl rfl)))
        · rw [← hf1_const c, hf12_eq c]; exact hf2_fix c _ (Or.inr (Or.inr (Or.inl rfl))))
    exact subdiv_global_fix_contra hact hnofix hedge (f1 1) hall_fix
      (x := ⟨a 0 * a 0, of_sq_mem_pure _ 0⟩) (y := ⟨a 2 * a 2, of_sq_mem_pure _ 2⟩)
      (u := ⟨a 0 * a 0, of_sq_mem_pure _ 0⟩) (v := ⟨a 1 * a 1, of_sq_mem_pure _ 1⟩)
      (z2Indep_subtype hZ2) (w3_ne_one_subtype hw3)
  · -- `n ≥ 5`: chain triples `(a k, a(k+1), a(k+2))` and fork `(a(n-4), a(n-3), a(n-1))`
    have hn5 : 5 ≤ n := by omega
    have hfold_lt : ∀ (m : ℕ) (hm : m + 1 < n),
        foldD n hn (a ⟨m, by omega⟩) = PresentedGroup.of ⟨m, by omega⟩ := by
      intro m hm
      rw [show foldD n hn (a ⟨m, by omega⟩) = PresentedGroup.of (foldDIdx n hn ⟨m, by omega⟩) from
        artinHom_of _ _ _ _]
      congr 1
      unfold foldDIdx
      simp [hm]
    have hfold_last : foldD n hn (a ⟨n - 1, by omega⟩) = PresentedGroup.of ⟨n - 2, by omega⟩ := by
      rw [show foldD n hn (a ⟨n - 1, by omega⟩) =
          PresentedGroup.of (foldDIdx n hn ⟨n - 1, by omega⟩) from artinHom_of _ _ _ _]
      congr 1
      unfold foldDIdx
      have hnot : ¬ (n - 1 + 1 < n) := by omega
      simp [hnot]
    have hchain_ex : ∀ (k : ℕ) (hk : k + 3 < n),
        let ak0 := a ⟨k, by omega⟩
        let ak1 := a ⟨k + 1, by omega⟩
        let ak2 := a ⟨k + 2, by omega⟩
        ∃ f : ArtinGroup (coxeterD n) → V ⊕ T.edgeSet,
          (∀ (g : ArtinGroup (coxeterD n)) (p : PBD n),
            ((p : ArtinGroup (coxeterD n)) = g * (ak0 * ak0) * g⁻¹ ∨
             (p : ArtinGroup (coxeterD n)) = g * (ak1 * ak1) * g⁻¹ ∨
             (p : ArtinGroup (coxeterD n)) = g * (ak2 * ak2) * g⁻¹ ∨
             (p : ArtinGroup (coxeterD n)) = g * ((ak0 * ak1) ^ 3) * g⁻¹ ∨
             (p : ArtinGroup (coxeterD n)) = g * ((ak1 * ak2) ^ 3) * g⁻¹) →
            p • f g = f g) ∧
          (∀ (g : ArtinGroup (coxeterD n)) (v' : V ⊕ T.edgeSet),
            (∀ p : PBD n,
              ((p : ArtinGroup (coxeterD n)) = g * (ak0 * ak0) * g⁻¹ ∨
               (p : ArtinGroup (coxeterD n)) = g * (ak1 * ak1) * g⁻¹ ∨
               (p : ArtinGroup (coxeterD n)) = g * ((ak0 * ak1) ^ 3) * g⁻¹) →
              p • v' = v') → v' = f g) ∧
          (∀ (g : ArtinGroup (coxeterD n)) (v' : V ⊕ T.edgeSet),
            (∀ p : PBD n,
              ((p : ArtinGroup (coxeterD n)) = g * (ak1 * ak1) * g⁻¹ ∨
               (p : ArtinGroup (coxeterD n)) = g * (ak2 * ak2) * g⁻¹ ∨
               (p : ArtinGroup (coxeterD n)) = g * ((ak1 * ak2) ^ 3) * g⁻¹) →
              p • v' = v') → v' = f g) ∧
          (∀ g : ArtinGroup (coxeterD n),
            f (g * ak0) = f g ∧ f (g * ak1) = f g ∧ f (g * ak2) = f g) ∧
          Z2Indep (ak0 * ak0) (ak2 * ak2) ∧
          w3 (ak0 * ak0) (ak1 * ak1) ≠ 1 := by
      intro k hk
      exact d_triple_family hk hT hact hedge (foldD n hn)
        ⟨k, by omega⟩ ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩
        (coxeterD_chain_rel2 hk) (coxeterD_chain_rel3 (by omega))
        (coxeterD_chain_rel3 (by omega))
        (hfold_lt k (by omega)) (hfold_lt (k + 1) (by omega)) (hfold_lt (k + 2) (by omega))
    have hfork_02 : a ⟨n - 4, by omega⟩ * a ⟨n - 1, by omega⟩ =
        a ⟨n - 1, by omega⟩ * a ⟨n - 4, by omega⟩ :=
      artin_rel2 (by intro h; have := Fin.mk.inj h; omega) (by
        rw [coxeterD_val n ⟨n - 4, by omega⟩ ⟨n - 1, by omega⟩
          (by intro h; have := Fin.mk.inj h; omega)]
        have hi : (⟨n - 4, by omega⟩ : Fin n).val = n - 4 := rfl
        have hj : (⟨n - 1, by omega⟩ : Fin n).val = n - 1 := rfl
        rw [hi, hj]
        split_ifs <;> first | rfl | omega)
    have hfork_01 : a ⟨n - 4, by omega⟩ * a ⟨n - 3, by omega⟩ * a ⟨n - 4, by omega⟩ =
        a ⟨n - 3, by omega⟩ * a ⟨n - 4, by omega⟩ * a ⟨n - 3, by omega⟩ := by
      have h := coxeterD_chain_rel3 (n := n) (k := n - 4) (by omega)
      have heq : (⟨n - 4 + 1, by omega⟩ : Fin n) = ⟨n - 3, by omega⟩ := Fin.ext (by simp; omega)
      simpa [a, heq] using h
    have hfork_12 : a ⟨n - 3, by omega⟩ * a ⟨n - 1, by omega⟩ * a ⟨n - 3, by omega⟩ =
        a ⟨n - 1, by omega⟩ * a ⟨n - 3, by omega⟩ * a ⟨n - 1, by omega⟩ :=
      artin_rel3 (by intro h; have := Fin.mk.inj h; omega) (by
        rw [coxeterD_val n ⟨n - 3, by omega⟩ ⟨n - 1, by omega⟩
          (by intro h; have := Fin.mk.inj h; omega)]
        have hi : (⟨n - 3, by omega⟩ : Fin n).val = n - 3 := rfl
        have hj : (⟨n - 1, by omega⟩ : Fin n).val = n - 1 := rfl
        rw [hi, hj]
        split_ifs <;> first | rfl | omega)
    have hφ_fork1 : foldD n hn (a ⟨n - 3, by omega⟩) =
        PresentedGroup.of ⟨n - 4 + 1, by omega⟩ := by
      rw [hfold_lt (n - 3) (by omega)]
      congr 1; exact Fin.ext (by simp; omega)
    have hφ_fork2 : foldD n hn (a ⟨n - 1, by omega⟩) =
        PresentedGroup.of ⟨n - 4 + 2, by omega⟩ := by
      rw [hfold_last]
      congr 1; exact Fin.ext (by simp; omega)
    obtain ⟨fFork, hfFork_fix, hfFork_u01, _, hfFork_mul, _, _⟩ :=
      d_triple_family (n := n) (k := n - 4) (by omega) hT hact hedge (foldD n hn)
        ⟨n - 4, by omega⟩ ⟨n - 3, by omega⟩ ⟨n - 1, by omega⟩
        hfork_02 hfork_01 hfork_12
        (hfold_lt (n - 4) (by omega)) hφ_fork1 hφ_fork2
    let fC : (k : ℕ) → (hk : k + 3 < n) → ArtinGroup (coxeterD n) → V ⊕ T.edgeSet :=
      fun k hk => (hchain_ex k hk).choose
    have hfC_spec : ∀ k hk, _ := fun k hk => (hchain_ex k hk).choose_spec
    have hfC_step : ∀ (k : ℕ) (hk1 : k + 4 < n) (g : ArtinGroup (coxeterD n)),
        fC k (by omega) g = fC (k + 1) hk1 g := by
      intro k hk1 g
      apply (hfC_spec (k + 1) hk1).2.1 g (fC k (by omega) g)
      intro p hp
      apply (hfC_spec k (by omega)).1 g p
      have heq2 : (⟨k + 1 + 1, by omega⟩ : Fin n) = ⟨k + 2, by omega⟩ := Fin.ext rfl
      rcases hp with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl (by simpa [heq2] using h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by simpa [heq2] using h))))
    have hfC_eq0 : ∀ (k : ℕ) (hk : k + 3 < n) (g : ArtinGroup (coxeterD n)),
        fC k hk g = fC 0 (by omega) g := by
      intro k
      induction k with
      | zero => intro hk g; rfl
      | succ k ih =>
        intro hk g
        rw [← hfC_step k hk g, ih (by omega) g]
    have hfFork_eq : ∀ g : ArtinGroup (coxeterD n), fFork g = fC 0 (by omega) g := by
      intro g
      rw [← hfC_eq0 (n - 4) (by omega) g]
      symm
      apply hfFork_u01 g (fC (n - 4) (by omega) g)
      intro p hp
      apply (hfC_spec (n - 4) (by omega)).1 g p
      have heq1 : (⟨n - 4 + 1, by omega⟩ : Fin n) = ⟨n - 3, by omega⟩ := Fin.ext (by simp; omega)
      rcases hp with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (by simpa [heq1] using h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa [heq1] using h))))
    have hf0_const : ∀ g : ArtinGroup (coxeterD n), fC 0 (by omega) g = fC 0 (by omega) 1 :=
      artin_const_of_right_mul (fC 0 (by omega)) (fun g i => by
        by_cases hi : i.val + 3 < n
        · rw [← hfC_eq0 i.val hi (g * a i), ← hfC_eq0 i.val hi g]
          have hi_eq : (⟨i.val, by omega⟩ : Fin n) = i := Fin.ext rfl
          simpa [hi_eq] using ((hfC_spec i.val hi).2.2.2.1 g).1
        · by_cases hi3 : i.val = n - 3
          · rw [← hfC_eq0 (n - 4) (by omega) (g * a i), ← hfC_eq0 (n - 4) (by omega) g]
            have hi_eq : (⟨n - 4 + 1, by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
            simpa [hi_eq] using ((hfC_spec (n - 4) (by omega)).2.2.2.1 g).2.1
          · by_cases hi2 : i.val = n - 2
            · rw [← hfC_eq0 (n - 4) (by omega) (g * a i), ← hfC_eq0 (n - 4) (by omega) g]
              have hi_eq : (⟨n - 4 + 2, by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
              simpa [hi_eq] using ((hfC_spec (n - 4) (by omega)).2.2.2.1 g).2.2
            · have hi1 : i.val = n - 1 := by omega
              rw [← hfFork_eq (g * a i), ← hfFork_eq g]
              have hi_eq : (⟨n - 1, by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
              simpa [hi_eq] using (hfFork_mul g).2.2)
    have hall_fix : ∀ p : PBD n, p • fC 0 (by omega) 1 = fC 0 (by omega) 1 :=
      pure_fixes_vertex_of_gen_sq_conj (v := fC 0 (by omega) 1) (fun c i => by
        rw [← hf0_const c]
        by_cases hi : i.val + 3 < n
        · rw [← hfC_eq0 i.val hi c]
          exact (hfC_spec i.val hi).1 c _ (Or.inl rfl)
        · by_cases hi3 : i.val = n - 3
          · rw [← hfC_eq0 (n - 4) (by omega) c]
            have hi_eq : (⟨n - 4 + 1, by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
            exact (hfC_spec (n - 4) (by omega)).1 c _ (Or.inr (Or.inl (by rw [hi_eq])))
          · by_cases hi2 : i.val = n - 2
            · rw [← hfC_eq0 (n - 4) (by omega) c]
              have hi_eq : (⟨n - 4 + 2, by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
              exact (hfC_spec (n - 4) (by omega)).1 c _
                (Or.inr (Or.inr (Or.inl (by rw [hi_eq]))))
            · have hi1 : i.val = n - 1 := by omega
              rw [← hfFork_eq c]
              have hi_eq : (⟨n - 1, by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
              exact hfFork_fix c _ (Or.inr (Or.inr (Or.inl (by rw [hi_eq])))))
    have hZ2 := (hfC_spec 0 (by omega)).2.2.2.2.1
    have hw3 := (hfC_spec 0 (by omega)).2.2.2.2.2
    exact subdiv_global_fix_contra hact hnofix hedge (fC 0 (by omega) 1) hall_fix
      (x := ⟨a ⟨0, by omega⟩ * a ⟨0, by omega⟩, of_sq_mem_pure _ _⟩)
      (y := ⟨a ⟨2, by omega⟩ * a ⟨2, by omega⟩, of_sq_mem_pure _ _⟩)
      (u := ⟨a ⟨0, by omega⟩ * a ⟨0, by omega⟩, of_sq_mem_pure _ _⟩)
      (v := ⟨a ⟨1, by omega⟩ * a ⟨1, by omega⟩, of_sq_mem_pure _ _⟩)
      (z2Indep_subtype hZ2) (w3_ne_one_subtype hw3)

end MO123843

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_123843.main) := by
  rintro (h1 | h2 | ⟨n, hn, h3⟩)
  · exact MO123843.not_hasFreeOrAbelianVertexStabs_PBH3 h1
  · exact MO123843.not_hasNontrivialFreeOrAbelianEdgeStabs_PBH4 h2
  · exact MO123843.not_hasNontrivialFreeOrAbelianEdgeStabs_PBD n hn h3
