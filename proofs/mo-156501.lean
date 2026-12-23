import OMAStatements.S_mo_156501
import Mathlib

open OMA.S_mo_156501

namespace Prf

lemma has_le {m n r : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n))
    (h : HasCommonInducedGraph G H r) : r ≤ min m n := by
  obtain ⟨g, h', _⟩ := h
  have h1 := Fintype.card_le_of_embedding g
  have h2 := Fintype.card_le_of_embedding h'
  simp only [Fintype.card_fin] at h1 h2
  omega

lemma has_zero {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    HasCommonInducedGraph G H 0 :=
  ⟨⟨fun i => i.elim0, by intro a; exact a.elim0⟩,
   ⟨fun i => i.elim0, by intro a; exact a.elim0⟩, fun i => i.elim0⟩

lemma le_L {m n r : ℕ} {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (h : HasCommonInducedGraph G H r) : r ≤ largestCommonOrder G H := by
  classical
  unfold largestCommonOrder
  have := has_le G H h
  exact Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨Finset.mem_Iic.2 this, h⟩)

lemma has_L {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    HasCommonInducedGraph G H (largestCommonOrder G H) := by
  classical
  unfold largestCommonOrder
  obtain ⟨b, hb, hbeq⟩ := Finset.exists_mem_eq_sup
    ((Finset.Iic (min m n)).filter (HasCommonInducedGraph G H))
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_Iic.2 (Nat.zero_le _), has_zero G H⟩⟩ id
  rw [hbeq]
  exact (Finset.mem_filter.1 hb).2

lemma L_le_min {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    largestCommonOrder G H ≤ min m n := has_le G H (has_L G H)

lemma has_symm {m n r : ℕ} {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (h : HasCommonInducedGraph G H r) : HasCommonInducedGraph H G r := by
  obtain ⟨g, f, hh⟩ := h
  exact ⟨f, g, fun i j => (hh i j).symm⟩

lemma L_symm {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    largestCommonOrder G H = largestCommonOrder H G :=
  le_antisymm (le_L (has_symm (has_L G H))) (le_L (has_symm (has_L H G)))

lemma has_iso_left {m m' n r : ℕ} {G : SimpleGraph (Fin m)} {G' : SimpleGraph (Fin m')}
    {H : SimpleGraph (Fin n)} (e : G ≃g G') (h : HasCommonInducedGraph G H r) :
    HasCommonInducedGraph G' H r := by
  obtain ⟨g, f, hh⟩ := h
  refine ⟨g.trans e.toEquiv.toEmbedding, f, ?_⟩
  intro i j
  exact (e.map_adj_iff).trans (hh i j)

lemma L_iso_left {m m' n : ℕ} {G : SimpleGraph (Fin m)} {G' : SimpleGraph (Fin m')}
    (H : SimpleGraph (Fin n)) (e : G ≃g G') :
    largestCommonOrder G H = largestCommonOrder G' H :=
  le_antisymm (le_L (has_iso_left e (has_L G H))) (le_L (has_iso_left e.symm (has_L G' H)))

lemma L_iso_right {m n n' : ℕ} (G : SimpleGraph (Fin m)) {H : SimpleGraph (Fin n)}
    {H' : SimpleGraph (Fin n')} (e : H ≃g H') :
    largestCommonOrder G H = largestCommonOrder G H' := by
  rw [L_symm G H, L_symm G H']
  exact L_iso_left G e

lemma has_trans {m n k r s : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n))
    (J : SimpleGraph (Fin k)) (h1 : HasCommonInducedGraph G H r)
    (h2 : HasCommonInducedGraph H J s) :
    ∃ t, r + s ≤ n + t ∧ HasCommonInducedGraph G J t := by
  classical
  obtain ⟨g1, f1, hh1⟩ := h1
  obtain ⟨f2, g2, hh2⟩ := h2
  set A : Finset (Fin n) := Finset.univ.map f1 with hAdef
  set B : Finset (Fin n) := Finset.univ.map f2 with hBdef
  have hA : A.card = r := by simp [A]
  have hB : B.card = s := by simp [B]
  have hc := Finset.card_union_add_card_inter A B
  have hu : (A ∪ B).card ≤ n := by simpa using Finset.card_le_univ (A ∪ B)
  refine ⟨(A ∩ B).card, by omega, ?_⟩
  let e := (A ∩ B).equivFin.symm
  have ex1 : ∀ x : Fin (A ∩ B).card, ∃ i, f1 i = (e x).1 := by
    intro x
    have := (Finset.mem_inter.1 (e x).2).1
    simpa [A] using this
  have ex2 : ∀ x : Fin (A ∩ B).card, ∃ i, f2 i = (e x).1 := by
    intro x
    have := (Finset.mem_inter.1 (e x).2).2
    simpa [B] using this
  choose p hp using ex1
  choose q hq using ex2
  have hp' : Function.Injective p := fun x y hxy => by
    have : (e x).1 = (e y).1 := by rw [← hp x, ← hp y, hxy]
    exact e.injective (Subtype.ext this)
  have hq' : Function.Injective q := fun x y hxy => by
    have : (e x).1 = (e y).1 := by rw [← hq x, ← hq y, hxy]
    exact e.injective (Subtype.ext this)
  refine ⟨⟨fun x => g1 (p x), g1.injective.comp hp'⟩, ⟨fun x => g2 (q x), g2.injective.comp hq'⟩, ?_⟩
  intro x y
  show G.Adj (g1 (p x)) (g1 (p y)) ↔ J.Adj (g2 (q x)) (g2 (q y))
  rw [hh1, hp x, hp y, ← hq x, ← hq y]
  exact hh2 _ _

lemma iso_of_common {n : ℕ} (G H : SimpleGraph (Fin n)) (h : HasCommonInducedGraph G H n) :
    Nonempty (G ≃g H) := by
  obtain ⟨g, f, hh⟩ := h
  have hg : Function.Bijective g := Finite.injective_iff_bijective.1 g.injective
  have hf : Function.Bijective f := Finite.injective_iff_bijective.1 f.injective
  let e := Equiv.ofBijective g hg
  refine ⟨⟨e.symm.trans (Equiv.ofBijective f hf), ?_⟩⟩
  intro a b
  have ha : g (e.symm a) = a := e.apply_symm_apply a
  have hb : g (e.symm b) = b := e.apply_symm_apply b
  have := hh (e.symm a) (e.symm b)
  rw [ha, hb] at this
  show H.Adj (f (e.symm a)) (f (e.symm b)) ↔ G.Adj a b
  exact this.symm

lemma has_of_iso {n : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H) :
    HasCommonInducedGraph G H n :=
  ⟨⟨id, fun _ _ h => h⟩, e.toEquiv.toEmbedding, fun i j => e.map_adj_iff.symm⟩

noncomputable def dd (L M : ℕ) : ℝ := if M = 0 then 0 else 1 - (L : ℝ) / (M : ℝ)

lemma gd_eq {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    graphDistance G H = dd (largestCommonOrder G H) (max m n) := by
  unfold graphDistance dd
  rw [Nat.cast_max]

lemma dd_nonneg (L M : ℕ) (h : L ≤ M) : 0 ≤ dd L M := by
  unfold dd
  split_ifs with h0
  · exact le_refl _
  · have hp : (0:ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero h0)
    have : (L:ℝ) / M ≤ 1 := (div_le_one hp).2 (by exact_mod_cast h)
    linarith

lemma dd_le_one (L M : ℕ) : dd L M ≤ 1 := by
  unfold dd
  split_ifs with h0
  · norm_num
  · have : (0:ℝ) ≤ (L:ℝ) / M := by positivity
    linarith

lemma c1 (n M L1 L2 L3 : ℝ) (hn : 0 < n) (hM : 0 < M) (hMn : M ≤ n)
    (h : L1 + L2 ≤ n + L3) (hL3 : 0 ≤ L3) :
    1 - L3 / M ≤ (1 - L1 / n) + (1 - L2 / n) := by
  have h1 : L3 / n ≤ L3 / M := div_le_div_of_nonneg_left hL3 hM hMn
  have h2 : (L1 + L2 - n) / n ≤ L3 / n := div_le_div_of_nonneg_right (by linarith) hn.le
  have e : (L1 + L2 - n) / n = L1 / n + L2 / n - 1 := by
    rw [sub_div, add_div, div_self hn.ne']
  linarith

lemma c2 (M b n La Lb L3 : ℝ) (hb : 0 < b) (hbM : b ≤ M) (hnb : n ≤ b) (hLb : Lb ≤ n)
    (h : La + Lb ≤ n + L3) :
    1 - L3 / M ≤ (1 - La / M) + (1 - Lb / b) := by
  have hM : 0 < M := hb.trans_le hbM
  have h1 : (La + Lb - n) / M ≤ L3 / M := div_le_div_of_nonneg_right (by linarith) hM.le
  have e : (La + Lb - n) / M = La / M - (n - Lb) / M := by ring
  have h2 : (n - Lb) / M ≤ (n - Lb) / b := div_le_div_of_nonneg_left (by linarith) hb hbM
  have e2 : (n - Lb) / b = n / b - Lb / b := by ring
  have h3 : n / b ≤ 1 := (div_le_one hb).2 hnb
  linarith

lemma tri_nat (m n k L1 L2 L3 : ℕ) (h1 : L1 ≤ min m n) (h2 : L2 ≤ min n k)
    (h3 : L3 ≤ min m k) (h : L1 + L2 ≤ n + L3) :
    dd L3 (max m k) ≤ dd L1 (max m n) + dd L2 (max n k) := by
  have n1 := dd_nonneg L1 (max m n) (h1.trans (min_le_max))
  have n2 := dd_nonneg L2 (max n k) (h2.trans (min_le_max))
  by_cases hM : max m k = 0
  · have : dd L3 (max m k) = 0 := by simp [dd, hM]
    rw [this]; linarith
  by_cases ha : max m n = 0
  · obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
    obtain rfl : L1 = 0 := by omega
    obtain rfl : L2 = 0 := by omega
    obtain rfl : L3 = 0 := by omega
    have hk : k ≠ 0 := by simpa using hM
    simp [dd, hk]
  by_cases hb : max n k = 0
  · obtain ⟨rfl, rfl⟩ : n = 0 ∧ k = 0 := by omega
    obtain rfl : L1 = 0 := by omega
    obtain rfl : L2 = 0 := by omega
    obtain rfl : L3 = 0 := by omega
    have hm : m ≠ 0 := by simpa using hM
    simp [dd, hm]
  simp only [dd, if_neg hM, if_neg ha, if_neg hb]
  have hL1n : (L1:ℝ) ≤ n := by exact_mod_cast (h1.trans (min_le_right _ _))
  have hL2n : (L2:ℝ) ≤ n := by exact_mod_cast (h2.trans (min_le_left _ _))
  have hR : (L1:ℝ) + L2 ≤ n + L3 := by exact_mod_cast h
  have hL3 : (0:ℝ) ≤ L3 := Nat.cast_nonneg _
  have hMp : (0:ℝ) < ((max m k : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)
  by_cases hI : m ≤ n ∧ k ≤ n
  · obtain ⟨hmn, hkn⟩ := hI
    rw [max_eq_right hmn, max_eq_left hkn]
    have hnp : (0:ℝ) < n := Nat.cast_pos.2 (by omega)
    have hle : ((max m k : ℕ) : ℝ) ≤ n := by exact_mod_cast max_le hmn hkn
    exact c1 n _ L1 L2 L3 hnp hMp hle hR hL3
  · rcases lt_or_ge n m with hnm | hnm
    · rcases le_or_gt k m with hkm | hkm
      · rw [max_eq_left hkm, max_eq_left hnm.le]
        have hbp : (0:ℝ) < ((max n k : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hb)
        have hbm : ((max n k : ℕ) : ℝ) ≤ m := by exact_mod_cast max_le hnm.le hkm
        have hnb : (n:ℝ) ≤ ((max n k : ℕ) : ℝ) := by exact_mod_cast le_max_left n k
        exact c2 m _ n L1 L2 L3 hbp hbm hnb hL2n hR
      · rw [max_eq_right hkm.le, max_eq_left hnm.le, max_eq_right (by omega : n ≤ k)]
        have hmp : (0:ℝ) < m := Nat.cast_pos.2 (by omega)
        have hmk : (m:ℝ) ≤ k := by exact_mod_cast hkm.le
        have hnm' : (n:ℝ) ≤ m := by exact_mod_cast hnm.le
        have := c2 k m n L2 L1 L3 hmp hmk hnm' hL1n (by linarith)
        linarith
    · have hkn : n < k := by omega
      rw [max_eq_right hkn.le, max_eq_right hnm, max_eq_right (by omega : m ≤ k)]
      have hnp : (0:ℝ) < n := Nat.cast_pos.2 (by omega)
      have hnk : (n:ℝ) ≤ k := by exact_mod_cast hkn.le
      have := c2 k n n L2 L1 L3 hnp hnk le_rfl hL1n (by linarith)
      linarith

lemma no_choice (n : ℕ) (hn : 2 ≤ n) : ¬ HasNaturalIsoChoice n := by
  rintro ⟨ch, h⟩
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  let w : Nonempty ((⊥ : SimpleGraph (Fin n)) ≃g (⊥ : SimpleGraph (Fin n))) := ⟨RelIso.refl _⟩
  let v : Fin n := ⟨0, by omega⟩
  obtain ⟨y, hy⟩ := exists_ne (ch ⊥ ⊥ w v)
  let b : (⊥ : SimpleGraph (Fin n)) ≃g (⊥ : SimpleGraph (Fin n)) :=
    ⟨Equiv.swap (ch ⊥ ⊥ w v) y, by intro a b; simp⟩
  have := h ⊥ ⊥ w (RelIso.refl _) b v
  change ch ⊥ ⊥ w v = Equiv.swap (ch ⊥ ⊥ w v) y (ch ⊥ ⊥ w v) at this
  rw [Equiv.swap_apply_left] at this
  exact hy this.symm

end Prf

open Prf in
theorem OMA.solution : type_of% @OMA.S_mo_156501.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n G H
    have hL := L_le_min G H
    rw [gd_eq]
    refine ⟨dd_nonneg _ _ (hL.trans min_le_max), dd_le_one _ _, ?_, ?_⟩
    · rw [gd_eq, L_symm G H, max_comm m n]
    · constructor
      · intro h0
        by_cases hM : max m n = 0
        · have hm : m = 0 := by omega
          have hn : n = 0 := by omega
          subst hm; subst hn
          exact ⟨⟨Equiv.refl _, fun {a} => a.elim0⟩⟩
        · simp only [dd, if_neg hM] at h0
          have hpos : (0:ℝ) < ((max m n : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)
          have h1 := (div_eq_one_iff_eq hpos.ne').1 (by linarith : (largestCommonOrder G H : ℝ) / ((max m n : ℕ) : ℝ) = 1)
          have h2 : largestCommonOrder G H = max m n := by exact_mod_cast h1
          have hmn : m = n := by omega
          subst hmn
          have hL' : largestCommonOrder G H = m := by omega
          have h3 := has_L G H
          rw [hL'] at h3
          exact iso_of_common G H h3
      · rintro ⟨e⟩
        have hmn : m = n := by simpa using Fintype.card_congr e.toEquiv
        subst hmn
        have hL' : largestCommonOrder G H = m :=
          le_antisymm (by simpa using L_le_min G H) (le_L (has_of_iso e))
        rw [hL', max_self]
        by_cases hm : m = 0 <;> simp [dd, hm]
  · intro m n k G H J
    rw [gd_eq, gd_eq, gd_eq]
    obtain ⟨t, ht, hJ⟩ := has_trans G H J (has_L G H) (has_L H J)
    have := le_L hJ
    exact tri_nat m n k _ _ _ (L_le_min G H) (L_le_min H J) (L_le_min G J) (by omega)
  · intro m m' n n' G G' H H' e1 e2
    have hm : m = m' := by simpa using Fintype.card_congr e1.toEquiv
    have hn : n = n' := by simpa using Fintype.card_congr e2.toEquiv
    subst hm; subst hn
    rw [gd_eq, gd_eq, L_iso_left H e1, L_iso_right G' e2]
  · exact no_choice
