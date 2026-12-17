-- Credit: @longvvy
import OMAReductions.R_arxiv_2609_08012_R1_H1_R1
import Mathlib

/-!
Proof of `OMA.R_arxiv_2609_08012_R1_H1_R1.H1`:
Every simple graph `G` on `n ≥ 2` vertices with average degree at least `d ≥ 2` contains at least
`n * d * (d - 1) * (d - 2)` labelled copies of any 3-edge non-star tight tree (`P_4`).

Proof outline:
1. Any 3-edge non-star 2-uniform tight tree on `Fin 4` is a path `{{a, b}, {b, c}, {c, d}}`.
2. By monotonicity of `d ↦ d(d - 1)(d - 2)` on `[2, ∞)`, reduce to `d = 2|E|/n > 2`.
3. By strong induction on `n`, repeatedly delete any vertex of degree `≤ 1`: deleting such a
   vertex does not increase `labelledCopies` while strictly increasing `n * dbar * (dbar - 1) * (dbar - 2)`.
4. When every vertex has degree `≥ 2`:
   - Express `labelledCopies + C = A`, where `A = ∑_{(u,v) ∈ E⃗} (d_u - 1)(d_v - 1)` and
     `C = ∑_{(u,v) ∈ E⃗} |N(u) ∩ N(v)|`.
   - For `w(u,v) = (1/d_u + 1/d_v)/2` and `w₀ = n / |E⃗|`, prove the exact algebraic identities
     `(d_u - 1)(d_v - 1) ≥ (1/w(u,v) - 1)^2` and
     `(1/w - 1)^2 ≥ (1/w₀ - 1)^2 + (2(w₀ - 1)/w₀^3)(w - w₀)`.
   - Summing over `E⃗` uses `∑ w(u,v) = n` to obtain `A ≥ |E⃗| (dbar - 1)^2`.
   - Since `|N(u) ∩ N(v)|^2 ≤ (d_u - 1)(d_v - 1)`, Cauchy–Schwarz gives `C^2 ≤ |E⃗| A`, whence
     `A - C ≥ |E⃗| (dbar - 1)(dbar - 2) = n * dbar * (dbar - 1) * (dbar - 2)`.
-/

namespace OMA.P_arxiv_2609_08012_R1_H1_R1_H1

open OMA.S_arxiv_2609_08012
open scoped BigOperators

private lemma card_filter_add_card_filter_not {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) := by
    rw [Finset.disjoint_filter]
    intro _ _ hp hnp
    exact hnp hp
  have hunion : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hx : p x <;> simp [hx]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * (∑ x ∈ s, (f x) ^ 2) := by
  have h0 : (0 : ℝ) ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hexp : (∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2) =
      2 * (s.card : ℝ) * (∑ x ∈ s, (f x) ^ 2) - 2 * (∑ x ∈ s, f x) ^ 2 := by
    have h1 : ∀ x ∈ s, (∑ y ∈ s, (f x - f y) ^ 2) =
        (s.card : ℝ) * (f x) ^ 2 - (2 * ∑ y ∈ s, f y) * f x + (∑ y ∈ s, (f y) ^ 2) := by
      intro x _
      have : (∑ y ∈ s, (f x - f y) ^ 2) =
          ∑ y ∈ s, ((f x) ^ 2 - (2 * f x) * f y + (f y) ^ 2) :=
        Finset.sum_congr rfl fun y _ => by ring
      rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

private lemma no_loop {n : ℕ} {host : Finset (Finset (Fin n))} (hhost : IsUniform 2 host)
    (v : Fin n) : ({v, v} : Finset (Fin n)) ∉ host := by
  intro hvv
  have h2 : ({v, v} : Finset (Fin n)).card = 2 := hhost _ hvv
  have h1 : ({v, v} : Finset (Fin n)).card = 1 := by simp
  omega

lemma nonstar_t3_is_path
    (tree : Finset (Finset (Fin (3 + 2 - 1)))) (htree : IsTightTree 2 3 tree)
    (hnonstar : ¬ ∃ c : Fin (3 + 2 - 1), ∀ e ∈ tree, c ∈ e) :
    ∃ (a b c d : Fin (3 + 2 - 1)),
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      tree = {{a, b}, {b, c}, {c, d}} := by
  rcases htree with ⟨hunif, _, order, hmap, hattach⟩
  let i0 : Fin 3 := ⟨0, by decide⟩
  let i1 : Fin 3 := ⟨1, by decide⟩
  let i2 : Fin 3 := ⟨2, by decide⟩
  have hmem_order : ∀ i : Fin 3, order i ∈ tree := fun i => by
    rw [← hmap]
    exact Finset.mem_map_of_mem order (Finset.mem_univ i)
  have htree_eq : tree = {order i0, order i1, order i2} := by
    ext e
    rw [← hmap, Finset.mem_map]
    simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j
      · left; rfl
      · right; left; rfl
      · right; right; rfl
    · rintro (rfl | rfl | rfl)
      · exact ⟨i0, rfl⟩
      · exact ⟨i1, rfl⟩
      · exact ⟨i2, rfl⟩
  have hcard0 : (order i0).card = 2 := hunif _ (hmem_order i0)
  have hcard1 : (order i1).card = 2 := hunif _ (hmem_order i1)
  have hcard2 : (order i2).card = 2 := hunif _ (hmem_order i2)
  -- Step 1: attach order i1 to order i0
  obtain ⟨c, hc1, p1, hp1_lt, hc_not0, her1_sub⟩ := hattach i1 (by decide)
  have hp1_eq : p1 = i0 := by
    fin_cases p1
    · rfl
    · exact absurd hp1_lt (by decide)
    · exact absurd hp1_lt (by decide)
  rw [hp1_eq] at her1_sub
  have hc0 : c ∉ order i0 := hc_not0 i0 (by decide)
  have her1_card : ((order i1).erase c).card = 1 := by
    rw [Finset.card_erase_of_mem hc1, hcard1]
  obtain ⟨b, hb_er1⟩ := Finset.card_pos.mp (by omega : 0 < ((order i1).erase c).card)
  have hbc : b ≠ c := Finset.ne_of_mem_erase hb_er1
  have hb1 : b ∈ order i1 := Finset.mem_of_mem_erase hb_er1
  have hb0 : b ∈ order i0 := her1_sub hb_er1
  have he1_eq : order i1 = {b, c} := by
    apply (Finset.eq_of_subset_of_card_le _ _).symm
    · exact Finset.insert_subset_iff.mpr ⟨hb1, Finset.singleton_subset_iff.mpr hc1⟩
    · rw [hcard1, Finset.card_pair hbc]
  have her0_card : ((order i0).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem hb0, hcard0]
  obtain ⟨a, ha_er0⟩ := Finset.card_pos.mp (by omega : 0 < ((order i0).erase b).card)
  have hab : a ≠ b := Finset.ne_of_mem_erase ha_er0
  have ha0 : a ∈ order i0 := Finset.mem_of_mem_erase ha_er0
  have he0_eq : order i0 = {a, b} := by
    apply (Finset.eq_of_subset_of_card_le _ _).symm
    · exact Finset.insert_subset_iff.mpr ⟨ha0, Finset.singleton_subset_iff.mpr hb0⟩
    · rw [hcard0, Finset.card_pair hab]
  have hac : a ≠ c := fun h => hc0 (h ▸ ha0)
  -- Step 2: attach order i2 to order p2 (p2 = i0 or p2 = i1)
  obtain ⟨d, hd2, p2, hp2_lt, hd_notprev, her2_sub⟩ := hattach i2 (by decide)
  have hd0 : d ∉ order i0 := hd_notprev i0 (by decide)
  have hd1 : d ∉ order i1 := hd_notprev i1 (by decide)
  have had : a ≠ d := fun h => hd0 (h ▸ ha0)
  have hbd : b ≠ d := fun h => hd0 (h ▸ hb0)
  have hcd : c ≠ d := fun h => hd1 (h ▸ hc1)
  have her2_card : ((order i2).erase d).card = 1 := by
    rw [Finset.card_erase_of_mem hd2, hcard2]
  obtain ⟨u, hu_er2⟩ := Finset.card_pos.mp (by omega : 0 < ((order i2).erase d).card)
  have hud : u ≠ d := Finset.ne_of_mem_erase hu_er2
  have hu2 : u ∈ order i2 := Finset.mem_of_mem_erase hu_er2
  have hup2 : u ∈ order p2 := her2_sub hu_er2
  have he2_eq : order i2 = {u, d} := by
    apply (Finset.eq_of_subset_of_card_le _ _).symm
    · exact Finset.insert_subset_iff.mpr ⟨hu2, Finset.singleton_subset_iff.mpr hd2⟩
    · rw [hcard2, Finset.card_pair hud]
  have hu_cases : u = a ∨ u = b ∨ u = c := by
    have hp2_cases : p2 = i0 ∨ p2 = i1 := by
      fin_cases p2
      · left; rfl
      · right; rfl
      · exact absurd hp2_lt (by decide)
    rcases hp2_cases with rfl | rfl
    · rw [he0_eq] at hup2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hup2
      rcases hup2 with h | h
      · left; exact h
      · right; left; exact h
    · rw [he1_eq] at hup2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hup2
      rcases hup2 with h | h
      · right; left; exact h
      · right; right; exact h
  rcases hu_cases with hua | hub | huc
  · -- u = a: path is d - a - b - c
    refine ⟨d, a, b, c, had.symm, hbd.symm, hcd.symm, hab, hac, hbc, ?_⟩
    rw [htree_eq, he0_eq, he1_eq, he2_eq, hua]
    ext e
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hda : ({a, d} : Finset (Fin (3 + 2 - 1))) = {d, a} := Finset.pair_comm a d
    rw [hda]
    tauto
  · -- u = b: star centered at b, contradiction
    exfalso
    apply hnonstar
    refine ⟨b, fun e he => ?_⟩
    rw [htree_eq, he0_eq, he1_eq, he2_eq, hub] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp
  · -- u = c: path is a - b - c - d
    refine ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ?_⟩
    rw [htree_eq, he0_eq, he1_eq, he2_eq, huc]

private def adj {n : ℕ} (host : Finset (Finset (Fin n))) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun w => ({v, w} : Finset (Fin n)) ∈ host)

private def deg {n : ℕ} (host : Finset (Finset (Fin n))) (v : Fin n) : ℕ :=
  (adj host v).card

private def dirEdges {n : ℕ} (host : Finset (Finset (Fin n))) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ host)

private def common {n : ℕ} (host : Finset (Finset (Fin n))) (u v : Fin n) : ℕ :=
  (adj host u ∩ adj host v).card

private lemma dirEdges_card {n : ℕ} (host : Finset (Finset (Fin n))) (hhost : IsUniform 2 host) :
    (dirEdges host).card = 2 * host.card := by
  have hp := Finset.card_eq_sum_card_fiberwise
    (f := fun p : Fin n × Fin n => ({p.1, p.2} : Finset (Fin n)))
    (s := dirEdges host) (t := host)
    (fun p hp => (Finset.mem_filter.mp hp).2)
  rw [hp]
  have hfib : ∀ e ∈ host,
      ((dirEdges host).filter (fun p : Fin n × Fin n =>
        ({p.1, p.2} : Finset (Fin n)) = e)).card = 2 := by
    intro e he
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (hhost e he)
    have hset : (dirEdges host).filter (fun p : Fin n × Fin n =>
        ({p.1, p.2} : Finset (Fin n)) = {u, v}) = {(u, v), (v, u)} := by
      ext ⟨x, y⟩
      simp only [dirEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨_, hpair⟩
        have hx : x = u ∨ x = v := by
          have : x ∈ ({u, v} : Finset (Fin n)) := by rw [← hpair]; simp
          simpa using this
        have hy : y = u ∨ y = v := by
          have : y ∈ ({u, v} : Finset (Fin n)) := by rw [← hpair]; simp
          simpa using this
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exfalso
          rw [hx, hy] at hpair
          have h1 : ({u, u} : Finset (Fin n)).card = 1 := by simp
          rw [hpair, Finset.card_pair huv] at h1
          omega
        · left; exact ⟨hx, hy⟩
        · right; exact ⟨hx, hy⟩
        · exfalso
          rw [hx, hy] at hpair
          have h1 : ({v, v} : Finset (Fin n)).card = 1 := by simp
          rw [hpair, Finset.card_pair huv] at h1
          omega
      · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
        · rw [hx, hy]; exact ⟨he, rfl⟩
        · rw [hx, hy]; exact ⟨by simpa [Finset.pair_comm] using he, Finset.pair_comm v u⟩
    rw [hset, Finset.card_pair (fun h => huv (Prod.mk.inj h).1)]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma sum_inv_deg_fst {n : ℕ} (host : Finset (Finset (Fin n)))
    (hdeg : ∀ v : Fin n, 1 ≤ deg host v) :
    (∑ p ∈ dirEdges host, (1 / (deg host p.1 : ℝ))) = (n : ℝ) := by
  have hpart := Finset.sum_fiberwise_of_maps_to
    (g := Prod.fst) (s := dirEdges host) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) (fun p => (1 / (deg host p.1 : ℝ)))
  rw [← hpart]
  have hterm : ∀ v : Fin n,
      (∑ p ∈ (dirEdges host).filter (fun p => p.1 = v), (1 / (deg host p.1 : ℝ))) = 1 := by
    intro v
    have hcongr : (∑ p ∈ (dirEdges host).filter (fun p => p.1 = v), (1 / (deg host p.1 : ℝ))) =
        ∑ _ ∈ (dirEdges host).filter (fun p => p.1 = v), (1 / (deg host v : ℝ)) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcard_fib : ((dirEdges host).filter (fun p => p.1 = v)).card = deg host v := by
      unfold deg adj dirEdges
      refine Finset.card_bij' (fun p _ => p.2) (fun w _ => (v, w)) ?_ ?_ ?_ ?_
      · rintro ⟨v', w⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rcases hp with ⟨he, rfl⟩
        exact he
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact ⟨hw, trivial⟩
      · rintro ⟨v', w⟩ hp
        simp only [Finset.mem_filter] at hp
        ext <;> simp [hp.2]
      · intro w _; rfl
    rw [hcard_fib]
    have hd_pos : (deg host v : ℝ) ≠ 0 := by
      exact_mod_cast (show deg host v ≠ 0 by have := hdeg v; omega)
    field_simp [hd_pos]
  rw [Finset.sum_congr rfl fun v _ => hterm v]
  simp

private lemma sum_inv_deg_snd {n : ℕ} (host : Finset (Finset (Fin n)))
    (hdeg : ∀ v : Fin n, 1 ≤ deg host v) :
    (∑ p ∈ dirEdges host, (1 / (deg host p.2 : ℝ))) = (n : ℝ) := by
  have hswap : (∑ p ∈ dirEdges host, (1 / (deg host p.2 : ℝ))) =
      ∑ p ∈ dirEdges host, (1 / (deg host p.1 : ℝ)) := by
    refine Finset.sum_bij' (fun p _ => (p.2, p.1)) (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [dirEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simpa [Finset.pair_comm] using hp
    · intro p hp
      simp only [dirEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simpa [Finset.pair_comm] using hp
    · rintro ⟨u, v⟩ _; rfl
    · rintro ⟨u, v⟩ _; rfl
    · intro p _; rfl
  rw [hswap]
  exact sum_inv_deg_fst host hdeg

private lemma fin4_exhaustive {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (t : Fin 4) : t = a ∨ t = b ∨ t = c ∨ t = d := by
  have hcard : ({a, b, c, d} : Finset (Fin 4)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hcd]
    · simp [hbc, hbd]
    · simp [hab, hac, had]
  have huniv : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hcard)
  have ht : t ∈ ({a, b, c, d} : Finset (Fin 4)) := by
    rw [huniv]; exact Finset.mem_univ t
  simpa only [Finset.mem_insert, Finset.mem_singleton] using ht

private lemma labelledCopies_path_add_common {n : ℕ}
    (host : Finset (Finset (Fin n))) (hhost : IsUniform 2 host)
    (tree : Finset (Finset (Fin (3 + 2 - 1))))
    (a b c d : Fin (3 + 2 - 1))
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (htree : tree = {{a, b}, {b, c}, {c, d}}) :
    labelledCopies (r := 2) (t := 3) tree host + (∑ p ∈ dirEdges host, common host p.1 p.2) =
      ∑ p ∈ dirEdges host, (deg host p.1 - 1) * (deg host p.2 - 1) := by
  classical
  have hcopy_iff : ∀ f : Fin 4 ↪ Fin n,
      (∀ e ∈ tree, e.map f ∈ host) ↔
        ({f a, f b} : Finset (Fin n)) ∈ host ∧
        ({f b, f c} : Finset (Fin n)) ∈ host ∧
        ({f c, f d} : Finset (Fin n)) ∈ host := by
    intro f
    rw [htree]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      Finset.map_insert, Finset.map_singleton]
  let Fibers :=
    Σ p : {p : Fin n × Fin n // p ∈ dirEdges host},
      {q : Fin n × Fin n //
        q.1 ∈ (adj host p.1.1).erase p.1.2 ∧
        q.2 ∈ (adj host p.1.2).erase p.1.1 ∧
        q.1 ≠ q.2}
  let fnOf : Fibers → Fin 4 → Fin n := fun ⟨⟨⟨u, v⟩, _⟩, ⟨⟨x, y⟩, _⟩⟩ t =>
    if t = a then x else if t = b then u else if t = c then v else y
  have hfn_inj : ∀ z : Fibers, Function.Injective (fnOf z) := by
    rintro ⟨⟨⟨u, v⟩, huv⟩, ⟨⟨x, y⟩, hx, hy, hxy⟩⟩ t₁ t₂ ht
    have huv_e : ({u, v} : Finset (Fin n)) ∈ host := (Finset.mem_filter.mp huv).2
    have huv_ne : u ≠ v := fun h => no_loop hhost u (h ▸ huv_e)
    have hxv : x ≠ v := Finset.ne_of_mem_erase hx
    have hxu_e : ({u, x} : Finset (Fin n)) ∈ host :=
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2
    have hxu : x ≠ u := fun h => no_loop hhost u (h ▸ hxu_e)
    have hyu : y ≠ u := Finset.ne_of_mem_erase hy
    have hyv_e : ({v, y} : Finset (Fin n)) ∈ host :=
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)).2
    have hyv : y ≠ v := fun h => no_loop hhost v (h ▸ hyv_e)
    dsimp only [fnOf] at ht
    rcases fin4_exhaustive hab hac had hbc hbd hcd t₁ with rfl | rfl | rfl | rfl <;>
      rcases fin4_exhaustive hab hac had hbc hbd hcd t₂ with rfl | rfl | rfl | rfl <;>
      simp only [↓reduceIte, hab, hac, had, hbc, hbd, hcd,
        hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm] at ht ⊢
    all_goals first | rfl | exact (hxu ht).elim | exact (hxv ht).elim | exact (hxy ht).elim |
      exact (hxu ht.symm).elim | exact (huv_ne ht).elim | exact (hyu ht.symm).elim |
      exact (hxv ht.symm).elim | exact (huv_ne ht.symm).elim | exact (hyv ht.symm).elim |
      exact (hxy ht.symm).elim | exact (hyu ht).elim | exact (hyv ht).elim
  let hequiv : {f : Fin 4 ↪ Fin n // ∀ e ∈ tree, e.map f ∈ host} ≃ Fibers :=
    { toFun := fun ⟨f, hf⟩ =>
        have hf' := (hcopy_iff f).mp hf
        ⟨⟨(f b, f c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf'.2.1⟩⟩,
         ⟨(f a, f d),
          Finset.mem_erase.mpr ⟨fun h => hac (f.injective h),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Finset.pair_comm] using hf'.1⟩⟩,
          Finset.mem_erase.mpr ⟨fun h => hbd (f.injective h).symm,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf'.2.2⟩⟩,
          fun h => had (f.injective h)⟩⟩
      invFun := fun z =>
        ⟨⟨fnOf z, hfn_inj z⟩, (hcopy_iff _).mpr <| by
          rcases z with ⟨⟨⟨u, v⟩, huv⟩, ⟨⟨x, y⟩, hx, hy, _⟩⟩
          have huv_e : ({u, v} : Finset (Fin n)) ∈ host := (Finset.mem_filter.mp huv).2
          have hxu_e : ({u, x} : Finset (Fin n)) ∈ host :=
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2
          have hyv_e : ({v, y} : Finset (Fin n)) ∈ host :=
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)).2
          dsimp only [Function.Embedding.coeFn_mk, fnOf]
          simp only [↓reduceIte, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
          exact ⟨by simpa [Finset.pair_comm] using hxu_e, huv_e, hyv_e⟩⟩
      left_inv := fun ⟨f, _⟩ => by
        apply Subtype.ext
        apply Function.Embedding.ext
        intro t
        dsimp only [Function.Embedding.coeFn_mk, fnOf]
        rcases fin4_exhaustive hab hac had hbc hbd hcd t with rfl | rfl | rfl | rfl <;>
          simp [hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
      right_inv := fun ⟨⟨⟨u, v⟩, huv⟩, ⟨⟨x, y⟩, hx, hy, hxy⟩⟩ => by
        have hb : fnOf ⟨⟨(u, v), huv⟩, ⟨(x, y), hx, hy, hxy⟩⟩ b = u := by
          simp [fnOf, hab.symm]
        have hc : fnOf ⟨⟨(u, v), huv⟩, ⟨(x, y), hx, hy, hxy⟩⟩ c = v := by
          simp [fnOf, hac.symm, hbc.symm]
        have ha : fnOf ⟨⟨(u, v), huv⟩, ⟨(x, y), hx, hy, hxy⟩⟩ a = x := by
          simp [fnOf]
        have hd : fnOf ⟨⟨(u, v), huv⟩, ⟨(x, y), hx, hy, hxy⟩⟩ d = y := by
          simp [fnOf, had.symm, hbd.symm, hcd.symm]
        refine Sigma.ext (Subtype.ext (Prod.ext hb hc)) ?_
        apply (Subtype.heq_iff_coe_eq (by
          intro q
          dsimp only [Function.Embedding.coeFn_mk]
          rw [hb, hc])).mpr
        exact Prod.ext ha hd }
  have hlc : labelledCopies tree host =
      ∑ p ∈ dirEdges host,
        (((adj host p.1).erase p.2 ×ˢ (adj host p.2).erase p.1).filter
          (fun q : Fin n × Fin n => q.1 ≠ q.2)).card := by
    unfold labelledCopies
    rw [Nat.card_eq_fintype_card, Fintype.card_congr hequiv, Fintype.card_sigma]
    have hcoe := Finset.sum_coe_sort (dirEdges host) (fun p =>
      Fintype.card {q : Fin n × Fin n //
        q.1 ∈ (adj host p.1).erase p.2 ∧
        q.2 ∈ (adj host p.2).erase p.1 ∧
        q.1 ≠ q.2})
    rw [hcoe]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fintype.card_subtype]
    congr 1
    ext ⟨x, y⟩
    simp [Finset.mem_product, and_assoc]
  rw [hlc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_e : ({p.1, p.2} : Finset (Fin n)) ∈ host := (Finset.mem_filter.mp hp).2
  have hp2_in : p.2 ∈ adj host p.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_e⟩
  have hp1_in : p.1 ∈ adj host p.2 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Finset.pair_comm] using hp_e⟩
  let S1 := (adj host p.1).erase p.2
  let S2 := (adj host p.2).erase p.1
  have hpart := card_filter_add_card_filter_not
    (s := S1 ×ˢ S2) (p := fun q : Fin n × Fin n => q.1 ≠ q.2)
  have hdiag : ((S1 ×ˢ S2).filter (fun q : Fin n × Fin n => ¬ q.1 ≠ q.2)).card =
      common host p.1 p.2 := by
    unfold common
    refine Finset.card_bij' (fun q _ => q.1) (fun w _ => (w, w)) ?_ ?_ ?_ ?_
    · rintro ⟨x, y⟩ hq
      simp only [Finset.mem_filter, Finset.mem_product, not_not] at hq
      rcases hq with ⟨⟨hx, hy⟩, rfl⟩
      exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hx, Finset.mem_of_mem_erase hy⟩
    · intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hw1, hw2⟩
      have hw_ne2 : w ≠ p.2 := fun h => no_loop hhost p.2 (h ▸ (Finset.mem_filter.mp hw2).2)
      have hw_ne1 : w ≠ p.1 := fun h => no_loop hhost p.1 (h ▸ (Finset.mem_filter.mp hw1).2)
      simp only [Finset.mem_filter, Finset.mem_product, not_not]
      exact ⟨⟨Finset.mem_erase.mpr ⟨hw_ne2, hw1⟩, Finset.mem_erase.mpr ⟨hw_ne1, hw2⟩⟩, trivial⟩
    · rintro ⟨x, y⟩ hq
      simp only [Finset.mem_filter, not_not] at hq
      ext <;> simp [hq.2]
    · intro w _; rfl
  rw [hdiag, Finset.card_product] at hpart
  have hS1 : S1.card = deg host p.1 - 1 := by
    dsimp only [S1, deg]
    exact Finset.card_erase_of_mem hp2_in
  have hS2 : S2.card = deg host p.2 - 1 := by
    dsimp only [S2, deg]
    exact Finset.card_erase_of_mem hp1_in
  rw [hS1, hS2] at hpart
  exact hpart

private lemma harmonic_sq_le_mul {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (1 / ((1 / (x + 1) + 1 / (y + 1)) / 2) - 1) ^ 2 ≤ x * y := by
  have hx1 : (0 : ℝ) < x + 1 := by linarith
  have hy1 : (0 : ℝ) < y + 1 := by linarith
  have hxy2 : (0 : ℝ) < x + y + 2 := by linarith
  have hw_pos : (0 : ℝ) < (1 / (x + 1) + 1 / (y + 1)) / 2 := by positivity
  have hdiff : x * y - (1 / ((1 / (x + 1) + 1 / (y + 1)) / 2) - 1) ^ 2 =
      (x - y) ^ 2 * (x * y - 1) / (x + y + 2) ^ 2 := by
    field_simp [hx1.ne', hy1.ne', hxy2.ne']
    ring
  have hxy_ge1 : (1 : ℝ) ≤ x * y := by nlinarith
  have hnonneg : (0 : ℝ) ≤ (x - y) ^ 2 * (x * y - 1) / (x + y + 2) ^ 2 := by
    apply div_nonneg
    · exact mul_nonneg (sq_nonneg _) (by linarith)
    · exact sq_nonneg _
  linarith

private lemma phi_tangent_le {w w0 : ℝ} (hw : 0 < w) (hw0 : 0 < w0) (hw0_le : w0 ≤ 1) :
    (1 / w0 - 1) ^ 2 + (2 * (w0 - 1) / w0 ^ 3) * (w - w0) ≤ (1 / w - 1) ^ 2 := by
  have hdiff : (1 / w - 1) ^ 2 -
      ((1 / w0 - 1) ^ 2 + (2 * (w0 - 1) / w0 ^ 3) * (w - w0)) =
      (w - w0) ^ 2 * (2 * w * (1 - w0) + w0) / (w ^ 2 * w0 ^ 3) := by
    field_simp [hw.ne', hw0.ne']
    ring
  have hnum : (0 : ℝ) ≤ (w - w0) ^ 2 * (2 * w * (1 - w0) + w0) := by
    apply mul_nonneg (sq_nonneg _)
    nlinarith
  have hden : (0 : ℝ) < w ^ 2 * w0 ^ 3 := by positivity
  have hnonneg : (0 : ℝ) ≤ (w - w0) ^ 2 * (2 * w * (1 - w0) + w0) / (w ^ 2 * w0 ^ 3) :=
    div_nonneg hnum hden.le
  linarith

private lemma min_deg2_case {n : ℕ} (hn : 2 ≤ n)
    (host : Finset (Finset (Fin n))) (hhost : IsUniform 2 host)
    (hcard : n < host.card) (hdeg2 : ∀ v : Fin n, 2 ≤ deg host v)
    (tree : Finset (Finset (Fin (3 + 2 - 1))))
    (a b c d : Fin (3 + 2 - 1))
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (htree : tree = {{a, b}, {b, c}, {c, d}}) :
    let dbar : ℝ := 2 * (host.card : ℝ) / (n : ℝ)
    (n : ℝ) * dbar * (dbar - 1) * (dbar - 2) ≤ (labelledCopies (r := 2) (t := 3) tree host : ℝ) := by
  intro dbar
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hM_nat : (dirEdges host).card = 2 * host.card := dirEdges_card host hhost
  let M : ℝ := ((dirEdges host).card : ℝ)
  have hM_eq : M = 2 * (host.card : ℝ) := by
    dsimp only [M]; exact_mod_cast hM_nat
  have hM_gt : 2 * (n : ℝ) < M := by
    rw [hM_eq]
    have : (n : ℝ) < (host.card : ℝ) := by exact_mod_cast hcard
    linarith
  have hM_pos : (0 : ℝ) < M := by linarith
  have hdbar_eq : dbar = M / (n : ℝ) := by
    dsimp only [dbar]; rw [hM_eq]
  have hdbar_gt2 : (2 : ℝ) < dbar := by
    rw [hdbar_eq, lt_div_iff₀ hn_pos]; linarith
  -- Express labelledCopies + C = A in ℝ
  have hnat := labelledCopies_path_add_common host hhost tree a b c d hab hac had hbc hbd hcd htree
  let A : ℝ := ∑ p ∈ dirEdges host, ((deg host p.1 : ℝ) - 1) * ((deg host p.2 : ℝ) - 1)
  let C : ℝ := ∑ p ∈ dirEdges host, (common host p.1 p.2 : ℝ)
  have hAC_eq : (labelledCopies tree host : ℝ) + C = A := by
    have hcast : ((labelledCopies tree host + ∑ p ∈ dirEdges host, common host p.1 p.2 : ℕ) : ℝ) =
        ((∑ p ∈ dirEdges host, (deg host p.1 - 1) * (deg host p.2 - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum] at hcast
    have hA_eq : (∑ p ∈ dirEdges host, (((deg host p.1 - 1) * (deg host p.2 - 1) : ℕ) : ℝ)) = A := by
      refine Finset.sum_congr rfl fun p _ => ?_
      have h1 : 1 ≤ deg host p.1 := by have := hdeg2 p.1; omega
      have h2 : 1 ≤ deg host p.2 := by have := hdeg2 p.2; omega
      rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_one]
    rw [hA_eq] at hcast
    exact hcast
  -- Step 1: A ≥ M * (dbar - 1)^2
  let w : Fin n × Fin n → ℝ := fun p => (1 / (deg host p.1 : ℝ) + 1 / (deg host p.2 : ℝ)) / 2
  let w0 : ℝ := (n : ℝ) / M
  have hw0_pos : 0 < w0 := div_pos hn_pos hM_pos
  have hw0_le1 : w0 ≤ 1 := by
    dsimp only [w0]
    rw [div_le_one hM_pos]
    linarith
  have hsum_w : (∑ p ∈ dirEdges host, w p) = (n : ℝ) := by
    have h1 := sum_inv_deg_fst host (fun v => by have := hdeg2 v; omega)
    have h2 := sum_inv_deg_snd host (fun v => by have := hdeg2 v; omega)
    have hadd : (∑ p ∈ dirEdges host, (1 / (deg host p.1 : ℝ) + 1 / (deg host p.2 : ℝ))) =
        2 * (n : ℝ) := by
      rw [Finset.sum_add_distrib, h1, h2]
      ring
    have hdiv : (∑ p ∈ dirEdges host, w p) =
        (∑ p ∈ dirEdges host, (1 / (deg host p.1 : ℝ) + 1 / (deg host p.2 : ℝ))) / 2 := by
      simp only [w, Finset.sum_div]
    rw [hdiv, hadd]
    ring
  have hsum_w_sub : (∑ p ∈ dirEdges host, (w p - w0)) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_w, Finset.sum_const, nsmul_eq_mul]
    change (n : ℝ) - M * ((n : ℝ) / M) = 0
    field_simp [hM_pos.ne']
    ring
  have hA_ge : M * (dbar - 1) ^ 2 ≤ A := by
    have hsum_le :
        (∑ p ∈ dirEdges host, ((1 / w0 - 1) ^ 2 + (2 * (w0 - 1) / w0 ^ 3) * (w p - w0))) ≤ A := by
      refine Finset.sum_le_sum fun p _ => ?_
      have hd1 : (2 : ℝ) ≤ (deg host p.1 : ℝ) := by exact_mod_cast hdeg2 p.1
      have hd2 : (2 : ℝ) ≤ (deg host p.2 : ℝ) := by exact_mod_cast hdeg2 p.2
      have hx : (1 : ℝ) ≤ (deg host p.1 : ℝ) - 1 := by linarith
      have hy : (1 : ℝ) ≤ (deg host p.2 : ℝ) - 1 := by linarith
      have hwp_pos : 0 < w p := by
        dsimp only [w]
        have : (0 : ℝ) < (deg host p.1 : ℝ) := by linarith
        have : (0 : ℝ) < (deg host p.2 : ℝ) := by linarith
        positivity
      have hstep1 := phi_tangent_le hwp_pos hw0_pos hw0_le1
      have hstep2 : (1 / w p - 1) ^ 2 ≤ ((deg host p.1 : ℝ) - 1) * ((deg host p.2 : ℝ) - 1) := by
        have hw_rw : w p = (1 / (((deg host p.1 : ℝ) - 1) + 1) +
            1 / (((deg host p.2 : ℝ) - 1) + 1)) / 2 := by
          dsimp only [w]; ring_nf
        rw [hw_rw]
        exact harmonic_sq_le_mul hx hy
      exact le_trans hstep1 hstep2
    have hlhs_eval :
        (∑ p ∈ dirEdges host, ((1 / w0 - 1) ^ 2 + (2 * (w0 - 1) / w0 ^ 3) * (w p - w0))) =
          M * (dbar - 1) ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
        hsum_w_sub, mul_zero, add_zero]
      have hinv : 1 / w0 = dbar := by
        dsimp only [w0]
        rw [hdbar_eq, one_div_div]
      rw [hinv]
    linarith
  -- Step 2: C^2 ≤ M * A via Cauchy–Schwarz
  have hC_nonneg : 0 ≤ C :=
    Finset.sum_nonneg fun p _ => Nat.cast_nonneg _
  have hC_sq : C ^ 2 ≤ M * A := by
    have hcs := sq_sum_le_card_mul_sum_sq (dirEdges host)
      (fun p => (common host p.1 p.2 : ℝ))
    have hsum_sq : (∑ p ∈ dirEdges host, (common host p.1 p.2 : ℝ) ^ 2) ≤ A := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_e : ({p.1, p.2} : Finset (Fin n)) ∈ host := (Finset.mem_filter.mp hp).2
      have hp2_in : p.2 ∈ adj host p.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_e⟩
      have hp1_in : p.1 ∈ adj host p.2 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Finset.pair_comm] using hp_e⟩
      have hc_le1 : common host p.1 p.2 ≤ deg host p.1 - 1 := by
        have hsub : adj host p.1 ∩ adj host p.2 ⊆ (adj host p.1).erase p.2 := by
          intro w hw
          rcases Finset.mem_inter.mp hw with ⟨hw1, hw2⟩
          refine Finset.mem_erase.mpr ⟨?_, hw1⟩
          intro h
          exact no_loop hhost p.2 (h ▸ (Finset.mem_filter.mp hw2).2)
        calc common host p.1 p.2
            ≤ ((adj host p.1).erase p.2).card := Finset.card_le_card hsub
          _ = deg host p.1 - 1 := Finset.card_erase_of_mem hp2_in
      have hc_le2 : common host p.1 p.2 ≤ deg host p.2 - 1 := by
        have hsub : adj host p.1 ∩ adj host p.2 ⊆ (adj host p.2).erase p.1 := by
          intro w hw
          rcases Finset.mem_inter.mp hw with ⟨hw1, hw2⟩
          refine Finset.mem_erase.mpr ⟨?_, hw2⟩
          intro h
          exact no_loop hhost p.1 (h ▸ (Finset.mem_filter.mp hw1).2)
        calc common host p.1 p.2
            ≤ ((adj host p.2).erase p.1).card := Finset.card_le_card hsub
          _ = deg host p.2 - 1 := Finset.card_erase_of_mem hp1_in
      have h1 : 1 ≤ deg host p.1 := by have := hdeg2 p.1; omega
      have h2 : 1 ≤ deg host p.2 := by have := hdeg2 p.2; omega
      have hc1_r : (common host p.1 p.2 : ℝ) ≤ (deg host p.1 : ℝ) - 1 := by
        have : (common host p.1 p.2 : ℝ) ≤ ((deg host p.1 - 1 : ℕ) : ℝ) := by exact_mod_cast hc_le1
        rwa [Nat.cast_sub h1, Nat.cast_one] at this
      have hc2_r : (common host p.1 p.2 : ℝ) ≤ (deg host p.2 : ℝ) - 1 := by
        have : (common host p.1 p.2 : ℝ) ≤ ((deg host p.2 - 1 : ℕ) : ℝ) := by exact_mod_cast hc_le2
        rwa [Nat.cast_sub h2, Nat.cast_one] at this
      have hc0 : (0 : ℝ) ≤ (common host p.1 p.2 : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hmul : M * (∑ p ∈ dirEdges host, (common host p.1 p.2 : ℝ) ^ 2) ≤ M * A :=
      mul_le_mul_of_nonneg_left hsum_sq hM_pos.le
    exact le_trans hcs hmul
  -- Step 3: Conclude M * (dbar - 1) * (dbar - 2) ≤ A - C
  let s : ℝ := Real.sqrt (A / M)
  have hA_nonneg : 0 ≤ A := by
    have : 0 ≤ M * (dbar - 1) ^ 2 := by positivity
    linarith
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = A / M := Real.sq_sqrt (div_nonneg hA_nonneg hM_pos.le)
  have hA_eq_s : A = M * s ^ 2 := by
    rw [hs_sq]
    field_simp [hM_pos.ne']
  have hs_ge : dbar - 1 ≤ s := by
    have hsq : (dbar - 1) ^ 2 ≤ s ^ 2 := by
      rw [hs_sq, le_div_iff₀ hM_pos]
      linarith
    nlinarith
  have hC_le : C ≤ M * s := by
    have hsq : C ^ 2 ≤ (M * s) ^ 2 := by
      calc C ^ 2 ≤ M * A := hC_sq
        _ = M * (M * s ^ 2) := by rw [hA_eq_s]
        _ = (M * s) ^ 2 := by ring
    have hMs_nonneg : 0 ≤ M * s := mul_nonneg hM_pos.le hs_nonneg
    nlinarith
  have hpoly : (dbar - 1) * (dbar - 2) ≤ s ^ 2 - s := by
    have : (s ^ 2 - s) - (dbar - 1) * (dbar - 2) = (s - (dbar - 1)) * (s + dbar - 2) := by ring
    nlinarith
  have htarget_M : M * (dbar - 1) * (dbar - 2) ≤ A - C := by
    calc M * (dbar - 1) * (dbar - 2)
        = M * ((dbar - 1) * (dbar - 2)) := by ring
      _ ≤ M * (s ^ 2 - s) := mul_le_mul_of_nonneg_left hpoly hM_pos.le
      _ = M * s ^ 2 - M * s := by ring
      _ ≤ A - C := by linarith
  have hnd : (n : ℝ) * dbar = M := by
    rw [hdbar_eq]
    field_simp [hn_pos.ne']
  rw [hnd]
  linarith

private lemma uniform2_card_le_one_of_n2 (host : Finset (Finset (Fin 2)))
    (hhost : IsUniform 2 host) : host.card ≤ 1 := by
  have hsub : host ⊆ {Finset.univ} := by
    intro e he
    rw [Finset.mem_singleton]
    exact Finset.eq_univ_of_card e (by simpa using hhost e he)
  exact le_trans (Finset.card_le_card hsub) (by simp)

lemma main_bound (tree : Finset (Finset (Fin (3 + 2 - 1))))
    (a b c d : Fin (3 + 2 - 1))
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (htree : tree = {{a, b}, {b, c}, {c, d}}) :
    ∀ (n : ℕ), 2 ≤ n →
    ∀ (host : Finset (Finset (Fin n))), IsUniform 2 host →
      n < host.card →
      let dbar : ℝ := 2 * (host.card : ℝ) / (n : ℝ)
      (n : ℝ) * dbar * (dbar - 1) * (dbar - 2) ≤ (labelledCopies (r := 2) (t := 3) tree host : ℝ) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro hm1 host hhost hcard
    by_cases hdeg2 : ∀ v : Fin (m + 1), 2 ≤ deg host v
    · exact min_deg2_case hm1 host hhost hcard hdeg2 tree a b c d hab hac had hbc hbd hcd htree
    · push Not at hdeg2
      obtain ⟨v, hv_lt⟩ := hdeg2
      have hm_ge2 : 2 ≤ m := by
        by_contra hlt
        have hm_eq1 : m = 1 := by omega
        subst hm_eq1
        have := uniform2_card_le_one_of_n2 host hhost
        omega
      let emb : Fin m ↪ Fin (m + 1) := v.succAboveEmb
      let host' : Finset (Finset (Fin m)) :=
        Finset.univ.filter (fun e => e.map emb ∈ host)
      have hhost' : IsUniform 2 host' := by
        intro e he
        have hm := hhost (e.map emb) (Finset.mem_filter.mp he).2
        rwa [Finset.card_map] at hm
      -- Relate host'.card + deg host v = host.card
      have hcard_split : host'.card + deg host v = host.card := by
        have hpart := card_filter_add_card_filter_not
          (s := host) (p := fun e : Finset (Fin (m + 1)) => v ∉ e)
        have hno_v : (host.filter (fun e => v ∉ e)).card = host'.card := by
          refine Finset.card_bij'
            (fun e he => e.preimage emb (emb.injective.injOn))
            (fun e _ => e.map emb) ?_ ?_ ?_ ?_
          · intro e he
            rcases Finset.mem_filter.mp he with ⟨he_host, hv_not⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hmp : (e.preimage emb (emb.injective.injOn)).map emb = e := by
              ext x
              simp only [Finset.mem_map, Finset.mem_preimage]
              constructor
              · rintro ⟨y, hy, rfl⟩; exact hy
              · intro hx
                have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
                obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hxv
                exact ⟨y, by rwa [show emb y = x from hy], hy⟩
            rwa [hmp]
          · intro e he
            refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).2, ?_⟩
            simp only [Finset.mem_map, not_exists, not_and]
            intro y _ hy
            exact Fin.succAbove_ne v y hy
          · intro e he
            rcases Finset.mem_filter.mp he with ⟨_, hv_not⟩
            ext x
            simp only [Finset.mem_map, Finset.mem_preimage]
            constructor
            · rintro ⟨y, hy, rfl⟩; exact hy
            · intro hx
              have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
              obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hxv
              exact ⟨y, by rwa [show emb y = x from hy], hy⟩
          · intro e _
            ext y
            simp
        have hwith_v : (host.filter (fun e => ¬ v ∉ e)).card = deg host v := by
          unfold deg adj
          refine Finset.card_bij'
            (fun e he =>
              if h : (e.erase v).Nonempty then h.choose else v)
            (fun w _ => {v, w}) ?_ ?_ ?_ ?_
          · intro e he
            rcases Finset.mem_filter.mp he with ⟨he_host, hv_in⟩
            push Not at hv_in
            have hne : (e.erase v).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro hemp
              have hcard_er : (e.erase v).card = 1 := by
                rw [Finset.card_erase_of_mem hv_in, hhost e he_host]
              rw [hemp] at hcard_er
              simp at hcard_er
            rw [dif_pos hne]
            have hw_er : hne.choose ∈ e.erase v := hne.choose_spec
            have hw_ne : hne.choose ≠ v := Finset.ne_of_mem_erase hw_er
            have hw_in : hne.choose ∈ e := Finset.mem_of_mem_erase hw_er
            have hsub : ({v, hne.choose} : Finset (Fin (m + 1))) ⊆ e :=
              Finset.insert_subset_iff.mpr ⟨hv_in, Finset.singleton_subset_iff.mpr hw_in⟩
            have heq : ({v, hne.choose} : Finset (Fin (m + 1))) = e :=
              Finset.eq_of_subset_of_card_le hsub
                (by rw [hhost e he_host, Finset.card_pair hw_ne.symm])
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [heq]⟩
          · intro w hw
            refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).2, ?_⟩
            simp
          · intro e he
            rcases Finset.mem_filter.mp he with ⟨he_host, hv_in⟩
            push Not at hv_in
            have hne : (e.erase v).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro hemp
              have hcard_er : (e.erase v).card = 1 := by
                rw [Finset.card_erase_of_mem hv_in, hhost e he_host]
              rw [hemp] at hcard_er
              simp at hcard_er
            rw [dif_pos hne]
            have hw_er : hne.choose ∈ e.erase v := hne.choose_spec
            have hw_ne : hne.choose ≠ v := Finset.ne_of_mem_erase hw_er
            have hw_in : hne.choose ∈ e := Finset.mem_of_mem_erase hw_er
            have hsub : ({v, hne.choose} : Finset (Fin (m + 1))) ⊆ e :=
              Finset.insert_subset_iff.mpr ⟨hv_in, Finset.singleton_subset_iff.mpr hw_in⟩
            exact Finset.eq_of_subset_of_card_le hsub
              (by rw [hhost e he_host, Finset.card_pair hw_ne.symm])
          · intro w hw
            have hw_e : ({v, w} : Finset (Fin (m + 1))) ∈ host := (Finset.mem_filter.mp hw).2
            have hw_ne : w ≠ v := fun h => no_loop hhost v (h ▸ hw_e)
            have her : ({v, w} : Finset (Fin (m + 1))).erase v = {w} := by
              ext x
              simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hx, rfl | rfl⟩
                · exact (hx rfl).elim
                · rfl
              · rintro rfl
                exact ⟨hw_ne, Or.inr rfl⟩
            have hne : (({v, w} : Finset (Fin (m + 1))).erase v).Nonempty := by
              rw [her]; exact Finset.singleton_nonempty w
            rw [dif_pos hne]
            have hmem := hne.choose_spec
            have hne_v : hne.choose ≠ v := Finset.ne_of_mem_erase hmem
            have hin : hne.choose ∈ ({v, w} : Finset (Fin (m + 1))) := Finset.mem_of_mem_erase hmem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hin
            rcases hin with h | h
            · exact (hne_v h).elim
            · exact h
        rw [← hno_v, ← hwith_v]
        exact hpart
      have hcard' : m < host'.card := by omega
      -- Monotonicity of labelledCopies under vertex deletion
      have hcopies_le : labelledCopies tree host' ≤ labelledCopies tree host := by
        unfold labelledCopies
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        refine Fintype.card_le_of_injective
          (fun ⟨f, hf⟩ => ⟨f.trans emb, fun e he => by
            have hmem := hf e he
            have hmem' := (Finset.mem_filter.mp hmem).2
            rwa [Finset.map_map] at hmem'⟩) ?_
        rintro ⟨f₁, _⟩ ⟨f₂, _⟩ heq
        apply Subtype.ext
        apply Function.Embedding.ext
        intro x
        have hfx : emb (f₁ x) = emb (f₂ x) :=
          congrArg (fun g => g.1 x) heq
        exact emb.injective hfx
      -- Apply IH to host'
      have hih := ih hm_ge2 host' hhost' hcard'
      -- Algebraic monotonicity of f(n, E)
      dsimp only at hih ⊢
      set E : ℝ := (host.card : ℝ)
      set E' : ℝ := (host'.card : ℝ)
      set k : ℝ := (deg host v : ℝ)
      set nR : ℝ := ((m + 1 : ℕ) : ℝ)
      set mR : ℝ := (m : ℝ)
      have hnR_eq : nR = mR + 1 := by
        dsimp only [nR, mR]; push_cast; ring
      have hE_eq : E = E' + k := by
        dsimp only [E, E', k]; exact_mod_cast hcard_split.symm
      have hk_le1 : k ≤ 1 := by
        dsimp only [k]; exact_mod_cast (show deg host v ≤ 1 by omega)
      have hmR_pos : 0 < mR := by dsimp only [mR]; exact_mod_cast (show 0 < m by omega)
      have hnR_pos : 0 < nR := by linarith
      have hE_gt : nR < E := by dsimp only [E, nR]; exact_mod_cast hcard
      set dbar : ℝ := 2 * E / nR
      set dbar' : ℝ := 2 * E' / mR
      have hdbar_gt2 : 2 < dbar := by
        dsimp only [dbar]; rw [lt_div_iff₀ hnR_pos]; linarith
      have hdbar_le : dbar ≤ dbar' := by
        dsimp only [dbar, dbar']
        rw [div_le_div_iff₀ hnR_pos hmR_pos]
        nlinarith
      have hfac1 : 2 * E - 2 * nR ≤ 2 * E' - 2 * mR := by linarith
      have hfac1_pos : 0 < 2 * E - 2 * nR := by linarith
      have hrewrite1 : nR * dbar * (dbar - 1) * (dbar - 2) =
          (2 * E - 2 * nR) * dbar * (dbar - 1) := by
        dsimp only [dbar]
        field_simp [hnR_pos.ne']
      have hrewrite2 : mR * dbar' * (dbar' - 1) * (dbar' - 2) =
          (2 * E' - 2 * mR) * dbar' * (dbar' - 1) := by
        dsimp only [dbar']
        field_simp [hmR_pos.ne']
      have hmono : nR * dbar * (dbar - 1) * (dbar - 2) ≤
          mR * dbar' * (dbar' - 1) * (dbar' - 2) := by
        rw [hrewrite1, hrewrite2]
        have hprod1 : (2 * E - 2 * nR) * dbar ≤ (2 * E' - 2 * mR) * dbar' := by nlinarith
        have hprod1_nonneg : 0 ≤ (2 * E' - 2 * mR) * dbar' := by nlinarith
        exact mul_le_mul hprod1 (by linarith) (by linarith) hprod1_nonneg
      have hcopies_r : (labelledCopies tree host' : ℝ) ≤ (labelledCopies tree host : ℝ) := by
        exact_mod_cast hcopies_le
      exact le_trans hmono (le_trans hih hcopies_r)

end OMA.P_arxiv_2609_08012_R1_H1_R1_H1

theorem OMA.solution : OMA.R_arxiv_2609_08012_R1_H1_R1.H1 := by
  intro n hn d hd host hhost hcard tree htree hnonstar
  have hlhs_eq : ((1 : ℕ).factorial : ℝ) * (n.choose 1 : ℝ) *
      OMA.S_arxiv_2609_08012.fallingFactorial d 3 =
      (n : ℝ) * d * (d - 1) * (d - 2) := by
    unfold OMA.S_arxiv_2609_08012.fallingFactorial
    rw [Nat.factorial_one, Nat.cast_one, one_mul, Nat.choose_one_right,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_zero]
    push_cast
    ring
  rw [hlhs_eq]
  have hd_ge2 : (2 : ℝ) ≤ d := by norm_num at hd; exact hd
  have hcard' : d / 2 * (n : ℝ) ≤ (host.card : ℝ) := by
    rwa [Nat.choose_one_right] at hcard
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  by_cases hgt : n < host.card
  · obtain ⟨a, b, c, dd, hab, hac, had, hbc, hbd, hcd, htree_eq⟩ :=
      OMA.P_arxiv_2609_08012_R1_H1_R1_H1.nonstar_t3_is_path tree htree hnonstar
    have hmain := OMA.P_arxiv_2609_08012_R1_H1_R1_H1.main_bound
      tree a b c dd hab hac had hbc hbd hcd htree_eq n hn host hhost hgt
    dsimp only at hmain
    set dbar : ℝ := 2 * (host.card : ℝ) / (n : ℝ)
    have hd_le_dbar : d ≤ dbar := by
      dsimp only [dbar]
      rw [le_div_iff₀ hn_pos]
      linarith
    have hmono : (n : ℝ) * d * (d - 1) * (d - 2) ≤
        (n : ℝ) * dbar * (dbar - 1) * (dbar - 2) := by
      have h1 : d * (d - 1) ≤ dbar * (dbar - 1) := by nlinarith
      have h2 : d * (d - 1) * (d - 2) ≤ dbar * (dbar - 1) * (dbar - 2) :=
        mul_le_mul h1 (by linarith) (by linarith) (by nlinarith)
      have h3 : (n : ℝ) * (d * (d - 1) * (d - 2)) ≤ (n : ℝ) * (dbar * (dbar - 1) * (dbar - 2)) :=
        mul_le_mul_of_nonneg_left h2 hn_pos.le
      linarith
    exact le_trans hmono hmain
  · have hle : (host.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show host.card ≤ n by omega)
    have hd_eq2 : d = 2 := by nlinarith
    rw [hd_eq2]
    have hzero : (n : ℝ) * 2 * (2 - 1) * (2 - 2) = 0 := by ring
    rw [hzero]
    exact Nat.cast_nonneg _
