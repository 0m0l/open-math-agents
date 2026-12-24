import FormalConjectures.ErdosProblems.«560»
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

section
open SimpleGraph Finset
open scoped Classical Nat

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @Erdos560.erdos_560.variants.lower_bound := fun n hn => by
  let B := completeBipartiteGraph (Fin n) (Fin n)
  have cB {V : Type} {G : SimpleGraph V} (S : Finset V) (hS : #S = n + n) (hG : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b) : B.IsContained G := by
    let e := finSumFinEquiv.trans (equivFinOfCardEq hS).symm
    have he : Function.Injective fun a => (e a : V) := Subtype.val_injective.comp e.injective
    exact ⟨⟨⟨fun a => (e a : V), fun {a b} h => hG _ (e a).2 _ (e b).2 fun heq => h.ne (he heq)⟩, he⟩⟩
  have hne : {m : ℕ | ∃ v : ℕ, ∃ F : SimpleGraph (Fin v), F.edgeSet.ncard = m ∧ ∀ R : SimpleGraph (Fin v), R ≤ F → B.IsContained R ∨ B.IsContained (F \ R)}.Nonempty := by
    let v := Nat.choose ((n + n) + (n + n)) (n + n)
    refine ⟨(⊤ : SimpleGraph (Fin v)).edgeSet.ncard, v, ⊤, rfl, fun R _ => ?_⟩
    let c (S : Finset (Fin v)) : Bool := decide (∃ a ∈ S, ∃ b ∈ S, R.Adj a b)
    have hcl {S : Finset (Fin v)} {d : Bool} (hm : ∀ e ⊆ S, #e = 2 → c e = d) {a b : Fin v} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) : decide (R.Adj a b) = d := by
      have hp : c {a, b} = decide (R.Adj a b) := decide_eq_decide.2 ⟨by
        rintro ⟨x, hx, y, hy, h⟩; simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (R.irrefl h).elim
        · exact h
        · exact h.symm
        · exact (R.irrefl h).elim, fun h => ⟨a, by simp, b, by simp, h⟩⟩
      exact hp.symm.trans (hm {a, b} (insert_subset ha (singleton_subset_iff.2 hb)) (card_pair_eq_two_iff.2 hab))
    rcases Combinatorics.Diagonal.hasRamseyProperty_choose (n + n) (n + n) c univ (by simp [v]) with ⟨S, -, hS, hm⟩ | ⟨S, -, hS, hm⟩
    · exact .inr (cB S hS fun a ha b hb hab => ⟨by simpa using hab, of_decide_eq_false (hcl hm ha hb hab)⟩)
    · exact .inl (cB S hS fun a ha b hb hab => of_decide_eq_true (hcl hm ha hb hab))
  obtain ⟨v, F, hm, hR⟩ := Nat.sInf_mem hne
  let Rc := {t : Finset (Fin v) × Finset (Fin v) // #t.1 = n ∧ #t.2 = n ∧ ∀ a ∈ t.1, ∀ b ∈ t.2, F.Adj a b}
  let rE (t : Rc) (p : t.1.1 × t.1.2) : F.edgeSet := ⟨s(p.1.1, p.2.1), t.2.2.2 _ p.1.2 _ p.2.2⟩
  have hrI (t : Rc) : Function.Injective (rE t) := fun p q h => by
    rcases Sym2.eq_iff.1 (congrArg Subtype.val h) with h | h
    · exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
    · exact (F.irrefl (t.2.2.2 _ p.1.2 _ (h.1 ▸ q.2.2))).elim
  have hrC (t : Rc) : Fintype.card (t.1.1 × t.1.2) = n ^ 2 := by simp [Fintype.card_prod, Fintype.card_coe, t.2.1, t.2.2.1, pow_two]
  have hcp {G : SimpleGraph (Fin v)} (hle : G ≤ F) (hf : B.IsContained G) : ∃ t : Rc, ∀ p : t.1.1 × t.1.2, G.Adj p.1.1 p.2.1 := by
    obtain ⟨f⟩ := hf; let a i := f (.inl i); let b i := f (.inr i); let A := univ.image a; let A' := univ.image b
    have hcr x (hx : x ∈ A) y (hy : y ∈ A') : G.Adj x y := by
      obtain ⟨i, -, rfl⟩ := mem_image.1 hx; obtain ⟨j, -, rfl⟩ := mem_image.1 hy; exact f.toHom.map_rel (by simp [B, completeBipartiteGraph])
    exact ⟨⟨(A, A'), (card_image_of_injective _ (fun _ _ h => Sum.inl.inj (f.injective h))).trans (by simp),
      (card_image_of_injective _ (fun _ _ h => Sum.inr.inj (f.injective h))).trans (by simp), fun x hx y hy => hle (hcr x hx y hy)⟩, fun p => hcr _ p.1.2 _ p.2.2⟩
  have hcl (c : F.edgeSet → Bool) : ∃ (t : Rc) (b : Bool), ∀ p, c (rE t p) = b := by
    let R : SimpleGraph (Fin v) := ⟨fun a b => ∃ h : F.Adj a b, c ⟨s(a, b), h⟩ = true,
      ⟨fun a b ⟨h, hc⟩ => ⟨h.symm, by rwa [show (⟨s(b, a), h.symm⟩ : F.edgeSet) = ⟨s(a, b), h⟩ from Subtype.ext Sym2.eq_swap]⟩⟩,
      ⟨fun _ h => F.irrefl h.1⟩⟩
    rcases hR R (fun _ _ h => h.1) with h | h
    · obtain ⟨t, ht⟩ := hcp (G := R) (fun _ _ h => h.1) h; exact ⟨t, true, fun p => (ht p).2⟩
    · obtain ⟨t, ht⟩ := hcp (G := F \ R) (fun _ _ h => h.1) h
      refine ⟨t, false, fun p => ?_⟩; cases he : c (rE t p) with | false => rfl | true => exact ((ht p).2 ⟨t.2.2.2 _ p.1.2 _ p.2.2, he⟩).elim
  have hRB : Fintype.card Rc * n ! ^ 2 ≤ (2 * F.edgeSet.ncard) ^ n := by
    let lf (t : Rc) : Fin n ≃ t.1.1 := (equivFinOfCardEq t.2.1).symm; let rf (t : Rc) : Fin n ≃ t.1.2 := (equivFinOfCardEq t.2.2.1).symm
    let darts (t : Rc × Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) : Fin n → F.Dart := fun i =>
      ⟨((lf t.1 (t.2.1 i)).1, (rf t.1 (t.2.2 i)).1), t.1.2.2.2 _ (lf t.1 (t.2.1 i)).2 _ (rf t.1 (t.2.2 i)).2⟩
    have eqS {s t : Finset (Fin v)} (e : Fin n ≃ s) (f : Fin n ≃ t) (h : ∀ i, (e i : Fin v) = f i) : s = t := by
      ext x; exact ⟨fun hx => by obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩; have h1 : (e i : Fin v) = x := congrArg Subtype.val hi; rw [← h1, h i]; exact (f i).2,
        fun hx => by obtain ⟨i, hi⟩ := f.surjective ⟨x, hx⟩; have h1 : (f i : Fin v) = x := congrArg Subtype.val hi; rw [← h1, ← h i]; exact (e i).2⟩
    have hinj : Function.Injective darts := by
      rintro ⟨s, σ, τ⟩ ⟨t, σ', τ'⟩ h
      have hl i : (lf s (σ i)).1 = (lf t (σ' i)).1 := congrArg (fun f => (f i).fst) h
      have hr i : (rf s (τ i)).1 = (rf t (τ' i)).1 := congrArg (fun f => (f i).snd) h
      have hst : s = t := Subtype.ext (Prod.ext (eqS (σ.trans (lf s)) (σ'.trans (lf t)) hl) (eqS (τ.trans (rf s)) (τ'.trans (rf t)) hr))
      subst t; rw [Equiv.ext fun i => (lf s).injective (Subtype.ext (hl i)), Equiv.ext fun i => (rf s).injective (Subtype.ext (hr i))]
    have he : #F.edgeFinset = F.edgeSet.ncard := by simp [edgeFinset, Set.ncard_eq_toFinset_card']
    simpa [Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin, F.dart_card_eq_twice_card_edges, he, pow_two, Nat.mul_assoc] using Fintype.card_le_of_injective darts hinj
  let E := F.edgeSet; let Bad (i : Rc × Bool) := {c : E → Bool // ∀ p, c (rE i.1 p) = i.2}
  letI (i : Rc × Bool) : Fintype (Bad i) := inferInstanceAs (Fintype {c : E → Bool // ∀ p, c (rE i.1 p) = i.2})
  have hE : Fintype.card E = F.edgeSet.ncard := (Nat.card_eq_fintype_card (α := E)).symm
  obtain ⟨t0, -⟩ := hcl (fun _ => false)
  have hsq : n ^ 2 ≤ F.edgeSet.ncard := by rw [← hrC t0, ← hE]; exact Fintype.card_le_of_injective (rE t0) (hrI t0)
  have hC : 2 ^ F.edgeSet.ncard ≤ (2 * Fintype.card Rc) * 2 ^ (F.edgeSet.ncard - n ^ 2) := calc
    2 ^ F.edgeSet.ncard = Fintype.card (E → Bool) := by simp [hE]
    _ ≤ Fintype.card (Sigma Bad) := Fintype.card_le_of_surjective (fun x : Sigma Bad => x.2.1) fun c => let ⟨t, b, ht⟩ := hcl c; ⟨⟨(t, b), c, ht⟩, rfl⟩
    _ = ∑ i : Rc × Bool, Fintype.card (Bad i) := Fintype.card_sigma
    _ ≤ ∑ _ : Rc × Bool, 2 ^ (F.edgeSet.ncard - n ^ 2) := sum_le_sum fun i _ => by
      let rest := {e : E // e ∉ Set.range (rE i.1)}
      have hinj : Function.Injective (fun c : Bad i => fun e : rest => c.1 e.1) := fun c d h =>
        Subtype.ext <| funext fun e => if he : e ∈ Set.range (rE i.1) then let ⟨p, hp⟩ := he; hp ▸ (c.2 p).trans (d.2 p).symm else congrFun h ⟨e, he⟩
      have hrest : Fintype.card rest = F.edgeSet.ncard - n ^ 2 := by
        rw [Fintype.card_subtype_compl (· ∈ Set.range (rE i.1)), hE, Fintype.card_congr (Equiv.ofInjective (rE i.1) (hrI i.1)).symm, hrC]
      simpa [Fintype.card_fun, hrest] using Fintype.card_le_of_injective _ hinj
    _ = _ := by simp [Fintype.card_prod, mul_comm]
  rw [show 2 ^ F.edgeSet.ncard = 2 ^ (n ^ 2) * 2 ^ (F.edgeSet.ncard - n ^ 2) by rw [← pow_add, Nat.add_sub_of_le hsq]] at hC
  have hct : 2 ^ (n ^ 2) * n ! ^ 2 ≤ 2 * (2 * F.edgeSet.ncard) ^ n :=
    (Nat.mul_le_mul_right _ (Nat.le_of_mul_le_mul_right hC (by positivity))).trans <| by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hRB
  rw [hm] at hct
  set m := sInf {m : ℕ | ∃ v : ℕ, ∃ F : SimpleGraph (Fin v), F.edgeSet.ncard = m ∧ ∀ R : SimpleGraph (Fin v), R ≤ F → B.IsContained R ∨ B.IsContained (F \ R)}
  by_contra! hmb
  have hmb' : (m : ℝ) ≤ 1 / 60 * (n : ℝ) ^ 2 * 2 ^ n := hmb
  let K : ℝ := 2 ^ (n ^ 2) * (n ! : ℝ) ^ 2; have hK : 0 < K := by dsimp [K]; positivity
  have hreal : K ≤ 2 * (2 * (m : ℝ)) ^ n := by dsimp [K]; exact_mod_cast hct
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (2 : ℝ) * m) (by linarith only [hmb'] : (2 : ℝ) * m ≤ ((n : ℝ) ^ 2 * 2 ^ n) / 30) n
  have hfac1 : (n : ℝ) ^ n ≤ 3 ^ n * (n ! : ℝ) := (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos n)).1 <|
    (Real.pow_div_factorial_le_exp n (by positivity) n).trans <| by rw [show Real.exp n = (Real.exp 1) ^ n by rw [← Real.exp_nat_mul, mul_one]]; exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le n
  have hfac := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ) ^ n) hfac1 2
  have hfrac : 2 * (3 / 10 : ℝ) ^ n < 1 := by have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 3 / 10) (by norm_num) (show 1 ≤ n by omega); norm_num at this; linarith
  have hc : K < K := calc
    K ≤ 2 * (2 * (m : ℝ)) ^ n := hreal
    _ ≤ 2 * (((n : ℝ) ^ 2 * 2 ^ n) / 30) ^ n := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = (2 * (1 / 30 : ℝ) ^ n * 2 ^ (n ^ 2)) * ((n : ℝ) ^ n) ^ 2 := by rw [div_eq_mul_inv, ← one_div, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, pow_two, Nat.mul_comm 2 n]; ring
    _ ≤ (2 * (1 / 30 : ℝ) ^ n * 2 ^ (n ^ 2)) * ((3 : ℝ) ^ n * (n ! : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = (2 * (3 / 10 : ℝ) ^ n) * K := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul, show (3 : ℝ) ^ 2 = 9 by norm_num]; dsimp [K]
      rw [show 2 * (1 / 30 : ℝ) ^ n * 2 ^ (n ^ 2) * ((9 : ℝ) ^ n * (n ! : ℝ) ^ 2) = 2 * ((1 / 30 : ℝ) ^ n * (9 : ℝ) ^ n) * (2 ^ (n ^ 2) * (n ! : ℝ) ^ 2) by ring, ← mul_pow]; norm_num
    _ < K := by simpa using mul_lt_mul_of_pos_right hfrac hK
  exact lt_irrefl _ hc

end
