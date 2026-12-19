import OMAReductions.R_erdos_558_R3
import Mathlib

open OMA.S_erdos_558 Filter Asymptotics Set
open scoped BigOperators

set_option maxHeartbeats 3000000 in
private lemma force_square (k : ℕ) : Forces k 2 2 (k^2 + k + 2) := by
  classical
  let m := k^2+k+2
  change Forces k 2 2 m
  intro c
  by_contra hbad
  let A : Finset (Fin m) := Finset.univ
  let P : Finset (Fin k × (Fin m × Fin m)) := Finset.univ ×ˢ A.offDiag
  let F (v : Fin m) (i : Fin k) := (A.erase v).filter fun u => c s(u,v) = i
  let w (v : Fin m) (p : Fin k × (Fin m × Fin m)) : ℕ :=
    if p.2.1 ∈ F v p.1 ∧ p.2.2 ∈ F v p.1 then 1 else 0
  let T := ∑ v ∈ A, ∑ p ∈ P, w v p
  have hA : A.card = m := by simp [A]
  have hP : P.card = k * (m*(m-1)) := by simp [P, hA, Finset.offDiag_card, Nat.mul_sub_left_distrib]
  have col (p : Fin k × (Fin m × Fin m)) (hp : p ∈ P) : ∑ v ∈ A, w v p ≤ 1 := by
    let D := A.filter fun v => p.2.1 ∈ F v p.1 ∧ p.2.2 ∈ F v p.1
    have hcard : ∑ v ∈ A, w v p = D.card := by
      calc
        _ = ∑ _v ∈ D, (1 : ℕ) := by simp only [D, w, Finset.sum_filter]
        _ = D.card := (Finset.card_eq_sum_ones D).symm
    rw [hcard]
    by_contra h
    obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq (show 2 ≤ D.card by omega)
    obtain ⟨_,_,hne⟩ := Finset.mem_offDiag.mp (Finset.mem_product.mp hp).2
    have hf {v u : Fin m} {i : Fin k} (h : u ∈ F v i) : u ≠ v ∧ c s(u,v) = i := by
      have hh := Finset.mem_filter.mp h
      exact ⟨(Finset.mem_erase.mp hh.1).1, hh.2⟩
    apply hbad
    refine ⟨p.1, {p.2.1,p.2.2}, S, ?_, by simp [hne], hSc, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hx hxs
      have h' := (Finset.mem_filter.mp (hS hxs)).2
      rcases Finset.mem_insert.mp hx with hxp | hxp
      · exact (hf h'.1).1 hxp.symm
      · exact (hf h'.2).1 (Finset.mem_singleton.mp hxp).symm
    · intro x hx v hv
      have h' := (Finset.mem_filter.mp (hS hv)).2
      rcases Finset.mem_insert.mp hx with hxp | hxp
      · exact hxp.symm ▸ (hf h'.1).2
      · exact (Finset.mem_singleton.mp hxp).symm ▸ (hf h'.2).2
  have hT : T ≤ k * (m*(m-1)) := by
    change (∑ v ∈ A, ∑ p ∈ P, w v p) ≤ _
    rw [Finset.sum_comm, ← hP]
    simpa only [Finset.card_eq_sum_ones] using Finset.sum_le_sum col
  have row (v : Fin m) : (m-1)^2 ≤ k * ((∑ p ∈ P, w v p) + (m-1)) := by
    have hF : ∑ i : Fin k, (F v i).card = m-1 := by
      rw [← Finset.card_eq_sum_card_fiberwise (s := A.erase v)
        (t := Finset.univ) (f := fun u => c s(u,v)) (by simp)]
      simp [A]
    have hwt (i : Fin k) : ∑ p ∈ A.offDiag, w v (i,p) = (F v i).card * ((F v i).card - 1) := by
      have hfilter : A.offDiag.filter (fun p => p.1 ∈ F v i ∧ p.2 ∈ F v i) = (F v i).offDiag := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_offDiag]
        exact ⟨fun ⟨⟨_,_,h⟩,hf,hg⟩ => ⟨hf,hg,h⟩, fun ⟨hf,hg,h⟩ =>
          ⟨⟨Finset.mem_of_mem_erase (Finset.mem_filter.mp hf).1,
             Finset.mem_of_mem_erase (Finset.mem_filter.mp hg).1,h⟩,hf,hg⟩⟩
      have hcard : (A.offDiag.filter (fun p => p.1 ∈ F v i ∧ p.2 ∈ F v i)).card =
          (F v i).card * ((F v i).card - 1) := by
        rw [hfilter, Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
      rw [Finset.card_eq_sum_ones (A.offDiag.filter _), Finset.sum_filter] at hcard
      simpa only [w] using hcard
    have hn (d : ℕ) : d^2 = d*(d-1) + d := by cases d <;> simp <;> ring
    have hsum : (∑ i : Fin k, (F v i).card^2) = (∑ p ∈ P, w v p) + (m-1) := by
      rw [show (∑ i : Fin k, (F v i).card^2) =
          ∑ i : Fin k, ((F v i).card*((F v i).card-1) + (F v i).card) from
        Finset.sum_congr rfl (fun i _ => hn _), Finset.sum_add_distrib, hF]
      congr 1
      simp only [P, Finset.sum_product, hwt]
    have hc : (∑ i : Fin k, (F v i).card)^2 ≤ (Finset.univ : Finset (Fin k)).card *
        ∑ i : Fin k, (F v i).card^2 := by
      exact sq_sum_le_card_mul_sum_sq
    rw [hF, hsum, Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  have htot : m*(m-1)^2 ≤ k*(T+m*(m-1)) := by
    have ht : (∑ _v ∈ A, (m-1)^2) ≤ ∑ v ∈ A, k * ((∑ p ∈ P, w v p) + (m-1)) :=
      Finset.sum_le_sum fun v _ => row v
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, hA,
      nsmul_eq_mul, nsmul_eq_mul] at ht
    exact ht
  have hfin : (m*(m-1))*(m-1) ≤ (m*(m-1))*(k^2+k) := calc
    _ = m*(m-1)^2 := by ring
    _ ≤ k*(T+m*(m-1)) := htot
    _ ≤ k*(k*(m*(m-1))+m*(m-1)) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hT _)
    _ = _ := by ring
  have hpos : 0 < m*(m-1) := by
    have hm : 2 ≤ m := by dsimp [m]; omega
    exact Nat.mul_pos (by omega) (by omega)
  have hcontra := Nat.le_of_mul_le_mul_left hfin hpos
  dsimp [m] at hcontra
  omega

private lemma forces_mono {k s t m n : ℕ} (h : m ≤ n) (hm : Forces k s t m) : Forces k s t n := by
  intro c
  let i : Fin m ↪ Fin n := ⟨Fin.castLE h, Fin.castLE_injective h⟩
  obtain ⟨a,S,T,hd,hs,ht,hc⟩ := hm (c ∘ Sym2.map i)
  refine ⟨a, S.map i, T.map i, (Finset.disjoint_map i).mpr hd, by simpa, by simpa, ?_⟩
  intro x hx y hy
  obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
  exact hc x' hx' y' hy'

set_option maxHeartbeats 3000000 in
private lemma avoid_square (k p : ℕ) (hp : p.Prime) (hpk : p ≤ k) : ¬ Forces k 2 2 (p^2) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  let e : Fin (p^2) ≃ ZMod p × ZMod p :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_prod, ZMod.card, pow_two])).symm
  let f (u v : Fin (p^2)) : ZMod p := (e u).2 + (e v).2 - (e u).1*(e v).1
  let c : Sym2 (Fin (p^2)) → Fin k := Sym2.lift ⟨fun u v => Fin.castLE hpk ((ZMod.finEquiv p).symm (f u v)), by
    intro u v
    have hh : f u v = f v u := by dsimp [f]; ring
    exact congrArg (fun z => Fin.castLE hpk ((ZMod.finEquiv p).symm z)) hh⟩
  intro h
  obtain ⟨a,S,T,hd,hS,hT,hc⟩ := h c
  obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp hS
  obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp hT
  have same {a b a' b' : Fin (p^2)} (h' : c s(a,b) = c s(a',b')) : f a b = f a' b' :=
    (ZMod.finEquiv p).symm.injective (Fin.castLE_injective hpk h')
  have hx : f u x = f v x := same ((hc _ (by simp) _ (by simp)).trans (hc _ (by simp) _ (by simp)).symm)
  have hy : f u y = f v y := same ((hc _ (by simp) _ (by simp)).trans (hc _ (by simp) _ (by simp)).symm)
  have hu : (e u).1 ≠ (e v).1 := by
    intro h1
    apply huv (e.injective (Prod.ext h1 ?_))
    dsimp [f] at hx
    rw [h1] at hx
    linear_combination hx
  have hx' : (e x).1 = (e y).1 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show ((e u).1-(e v).1)*((e x).1-(e y).1) = 0 by
      dsimp [f] at hx hy
      linear_combination hy - hx)).resolve_left (sub_ne_zero.mpr hu)
  have hux : f u x = f u y := same ((hc _ (by simp) _ (by simp)).trans (hc _ (by simp) _ (by simp)).symm)
  apply hxy (e.injective (Prod.ext hx' ?_))
  dsimp [f] at hux
  rw [hx'] at hux
  linear_combination hux

private lemma bounds (k : ℕ) : R k 2 2 ≤ k^2+k+2 ∧ ∀ p, p.Prime → p ≤ k → p^2 < R k 2 2 := by
  have hR : Forces k 2 2 (R k 2 2) :=
    Nat.sInf_mem (s := {m | Forces k 2 2 m}) ⟨_,force_square k⟩
  refine ⟨Nat.sInf_le (s := {m | Forces k 2 2 m}) (force_square k), fun p hp hk => ?_⟩
  exact lt_of_not_ge fun h => avoid_square k p hp hk (forces_mono h hR)

theorem OMA.solution : OMA.R_erdos_558_R3.H1 := bounds
