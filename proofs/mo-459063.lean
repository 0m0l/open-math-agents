import OMAStatements.S_mo_459063
import Mathlib
open OMA.S_mo_459063
namespace OMAAux_S_mo_459063
open scoped Classical
theorem uniq_prim {b b' k k' : ℕ} (hb : IsPrimitiveBase b) (hb' : IsPrimitiveBase b')
    (hk : 0 < k) (hk' : 0 < k') (h : b ^ k = b' ^ k') : b = b' ∧ k = k' := by
  have g0 : 0 < Nat.gcd k k' := Nat.gcd_pos_of_pos_left _ hk
  obtain ⟨g, i, j, gpos, cop, rfl, rfl⟩ : ∃ g i j : ℕ, 0 < g ∧ Nat.Coprime i j ∧ k = i * g ∧ k' = j * g := by
    obtain ⟨i, j, c, hi, hj⟩ := Nat.exists_coprime k k'
    exact ⟨_, i, j, g0, c, hi, hj⟩
  rw [pow_mul, pow_mul] at h
  have h2 : b ^ i = b' ^ j := Nat.pow_left_injective gpos.ne' h
  have ipos : 0 < i := Nat.pos_of_mul_pos_right hk
  have jpos : 0 < j := Nat.pos_of_mul_pos_right hk'
  obtain ⟨c, hc1, hc2⟩ := Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow cop h2
  have c2 : 2 ≤ c := by
    rcases c with _ | _ | c
    · rw [zero_pow jpos.ne'] at hc1
      have := hb.1; omega
    · rw [Nat.zero_add, one_pow] at hc1
      have := hb.1; omega
    · omega
  have j1 : j = 1 := by
    by_contra hne
    exact hb.2 c j c2 (by omega) hc1.symm
  have i1 : i = 1 := by
    by_contra hne
    exact hb'.2 c i c2 (by omega) hc2.symm
  subst i1 j1
  exact ⟨by simpa using h2, rfl⟩
theorem ex_prim : ∀ d : ℕ, 2 ≤ d → ∃ b k : ℕ, IsPrimitiveBase b ∧ 0 < k ∧ b ^ k = d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd
    by_cases h : IsPrimitiveBase d
    · exact ⟨d, 1, h, one_pos, pow_one d⟩
    · have : ∃ a k : ℕ, 2 ≤ a ∧ 2 ≤ k ∧ a ^ k = d := by
        by_contra hc
        exact h ⟨hd, fun a k ha hk e => hc ⟨a, k, ha, hk, e⟩⟩
      obtain ⟨a, k, ha, hk, e⟩ := this
      have lt : a < d := by
        rw [← e]
        calc a = a ^ 1 := (pow_one a).symm
          _ < a ^ k := Nat.pow_lt_pow_right (by omega) (by omega)
      obtain ⟨b, j, hb, hj, e'⟩ := ih a lt ha
      exact ⟨b, j * k, hb, Nat.mul_pos hj (by omega), by rw [pow_mul, e', e]⟩
open scoped Classical in
open scoped Classical in
theorem main_aux : ∀ (m : ℕ), 1 ≤ m →
    Nat.card (Factorizations m) =
      ∑ e : Profiles m, ∏ b : Base m, Fintype.card (Nat.Partition (e.val b).val)  := by
  intro m hm
  have : ∀ d : ℕ, ∃ p : ℕ × ℕ, 2 ≤ d → IsPrimitiveBase p.1 ∧ 0 < p.2 ∧ p.1 ^ p.2 = d := by
    intro d
    by_cases h : 2 ≤ d
    · obtain ⟨b, k, h1, h2, h3⟩ := ex_prim d h
      exact ⟨(b, k), fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨(0, 0), fun h' => absurd h' h⟩
  choose f hf using this
  have two : ∀ b k : ℕ, IsPrimitiveBase b → 0 < k → 2 ≤ b ^ k := by
    intro b k hb hk
    exact hb.1.trans (Nat.le_self_pow hk.ne' b)
  have fpow : ∀ b k : ℕ, IsPrimitiveBase b → 0 < k → f (b ^ k) = (b, k) := by
    intro b k hb hk
    obtain ⟨h1, h2, h3⟩ := hf _ (two b k hb hk)
    obtain ⟨e1, e2⟩ := uniq_prim h1 hb h2 hk h3
    exact Prod.ext e1 e2
  let G : (Σ e : Profiles m, ∀ b : Base m, Nat.Partition (e.val b).val) → Multiset ℕ :=
    fun x => ∑ b : Base m, (x.2 b).parts.map (fun k => b.val.val ^ k)
  have Gprod : ∀ x, (G x).prod = m := by
    intro x
    simp only [G, Multiset.prod_sum]
    conv_rhs => rw [← x.1.2]
    refine Finset.prod_congr rfl (fun b _ => ?_)
    conv_rhs => rw [← (x.2 b).parts_sum]
    induction (x.2 b).parts using Multiset.induction with
    | empty => simp
    | cons a s ih => simp [pow_add, ih]
  have Gmem : ∀ x, ∀ d ∈ G x, 2 ≤ d := by
    intro x d hd
    simp only [G, Multiset.mem_sum, Finset.mem_univ, true_and, Multiset.mem_map] at hd
    obtain ⟨b, k, hk, rfl⟩ := hd
    exact two _ _ b.2 ((x.2 b).parts_pos hk)
  let F : (Σ e : Profiles m, ∀ b : Base m, Nat.Partition (e.val b).val) → Factorizations m :=
    fun x => ⟨G x, Gmem x, Gprod x⟩
  have recover : ∀ x (c : Base m),
      ((G x).filter (fun d => (f d).1 = c.val.val)).map (fun d => (f d).2) = (x.2 c).parts := by
    intro x c
    have h1 : ∀ b : Base m, ((x.2 b).parts.map (fun k => b.val.val ^ k)).filter
        (fun d => (f d).1 = c.val.val)
        = if b = c then (x.2 b).parts.map (fun k => b.val.val ^ k) else 0 := by
      intro b
      split
      · rename_i h
        rw [Multiset.filter_eq_self]
        intro d hd
        obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hd
        rw [fpow _ _ b.2 ((x.2 b).parts_pos hk), h]
      · rename_i h
        rw [Multiset.filter_eq_nil]
        intro d hd
        obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hd
        rw [fpow _ _ b.2 ((x.2 b).parts_pos hk)]
        intro e
        exact h (Subtype.ext (Fin.ext e))
    have h2 : (G x).filter (fun d => (f d).1 = c.val.val)
        = (x.2 c).parts.map (fun k => c.val.val ^ k) := by
      have fs : ∀ (t : Finset (Base m)) (g : Base m → Multiset ℕ),
          (∑ b ∈ t, g b).filter (fun d => (f d).1 = c.val.val)
            = ∑ b ∈ t, (g b).filter (fun d => (f d).1 = c.val.val) := by
        intro t g
        induction t using Finset.induction with
        | empty => simp
        | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.filter_add, ih]
      have : (G x).filter (fun d => (f d).1 = c.val.val)
          = ∑ b : Base m, ((x.2 b).parts.map (fun k => b.val.val ^ k)).filter
            (fun d => (f d).1 = c.val.val) :=
        fs Finset.univ _
      rw [this]
      simp only [h1]
      rw [Finset.sum_ite_eq' Finset.univ c, if_pos (Finset.mem_univ c)]
    rw [h2, Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id (x.2 c).parts]
    refine Multiset.map_congr rfl (fun k hk => ?_)
    rw [Function.comp_apply, fpow _ _ c.2 ((x.2 c).parts_pos hk)]
    rfl
  have Fbij : Function.Bijective F := by
    constructor
    · intro x y hxy
      have h : G x = G y := congrArg Subtype.val hxy
      have parts : ∀ c, (x.2 c).parts = (y.2 c).parts := by
        intro c
        rw [← recover x c, ← recover y c, h]
      obtain ⟨e, π⟩ := x
      obtain ⟨e', π'⟩ := y
      have ee : e = e' := by
        apply Subtype.ext
        funext c
        apply Fin.ext
        rw [← (π c).parts_sum, ← (π' c).parts_sum, parts c]
      subst ee
      have : π = π' := funext (fun c => Nat.Partition.ext (parts c))
      rw [this]
    · rintro ⟨s, hs2, hsm⟩
      have dvd : ∀ d ∈ s, d ≤ m := by
        intro d hd
        exact Nat.le_of_dvd hm (hsm ▸ Multiset.dvd_prod hd)
      have bmem : ∀ d ∈ s, (f d).1 < m + 1 := by
        intro d hd
        obtain ⟨h1, h2, h3⟩ := hf d (hs2 d hd)
        have : (f d).1 ≤ d := (Nat.le_self_pow h2.ne' _).trans h3.le
        have := dvd d hd
        omega
      let T : Base m → Multiset ℕ := fun c =>
        (s.filter (fun d => (f d).1 = c.val.val)).map (fun d => (f d).2)
      have back : ∀ c : Base m, (T c).map (fun k => c.val.val ^ k)
          = s.filter (fun d => (f d).1 = c.val.val) := by
        intro c
        simp only [T, Multiset.map_map]
        conv_rhs => rw [← Multiset.map_id (s.filter (fun d => (f d).1 = c.val.val))]
        refine Multiset.map_congr rfl (fun d hd => ?_)
        rw [Multiset.mem_filter] at hd
        obtain ⟨_, _, h3⟩ := hf d (hs2 d hd.1)
        rw [Function.comp_apply, ← hd.2, h3]
        rfl
      have total : ∑ c : Base m, (T c).map (fun k => c.val.val ^ k) = s := by
        simp only [back]
        ext d
        rw [Multiset.count_sum']
        simp only [Multiset.count_filter]
        by_cases hd : d ∈ s
        · obtain ⟨h1, h2, h3⟩ := hf d (hs2 d hd)
          let c0 : Base m := ⟨⟨(f d).1, bmem d hd⟩, h1⟩
          rw [Finset.sum_eq_single c0]
          · rw [if_pos rfl]
          · intro c _ hc
            rw [if_neg]
            intro e
            exact hc (Subtype.ext (Fin.ext e.symm))
          · simp
        · rw [Multiset.count_eq_zero_of_notMem hd]
          simp
      have Tpos : ∀ c, ∀ k ∈ T c, 0 < k := by
        intro c k hk
        obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.mp hk
        exact (hf d (hs2 d (Multiset.mem_of_mem_filter hd))).2.1
      have powsum : ∀ (b : ℕ) (t : Multiset ℕ), (t.map (fun k => b ^ k)).prod = b ^ t.sum := by
        intro b t
        induction t using Multiset.induction with
        | empty => simp
        | cons a s ih => simp [pow_add, ih]
      have prodm : ∏ c : Base m, c.val.val ^ (T c).sum = m := by
        refine Eq.trans ?_ hsm
        conv_rhs => rw [← total]
        rw [Multiset.prod_sum]
        exact Finset.prod_congr rfl (fun c _ => (powsum _ _).symm)
      have small : ∀ c : Base m, (T c).sum < m + 1 := by
        intro c
        have h1 : c.val.val ^ (T c).sum ∣ m := by
          have := Finset.dvd_prod_of_mem (fun c : Base m => c.val.val ^ (T c).sum) (Finset.mem_univ c)
          exact this.trans (dvd_of_eq prodm)
        have h2 := Nat.le_of_dvd hm h1
        have h3 : (T c).sum < c.val.val ^ (T c).sum := Nat.lt_pow_self c.2.1
        omega
      let e : Profiles m := ⟨fun c => ⟨(T c).sum, small c⟩, prodm⟩
      let π : ∀ c : Base m, Nat.Partition (e.val c).val := fun c =>
        ⟨T c, fun {k} hk => Tpos c k hk, rfl⟩
      exact ⟨⟨e, π⟩, Subtype.ext total⟩
  rw [← Nat.card_congr (Equiv.ofBijective F Fbij), Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Fintype.card_pi]
end OMAAux_S_mo_459063

theorem OMA.solution : type_of% @OMA.S_mo_459063.main := by exact @OMAAux_S_mo_459063.main_aux
