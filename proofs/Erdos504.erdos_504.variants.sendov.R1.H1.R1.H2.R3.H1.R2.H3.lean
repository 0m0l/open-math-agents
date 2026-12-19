import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2

/-!
Gap contraction in the weighted formulation of Sendov's angle bound.
Rotate the three empty classes to K-3, K-2, K-1 and remove the last two,
on both half-circles. To transport an independent set there are two cases.
If it uses K-1, erase K-1. Its exclusion of zero protects the new seam.
Otherwise erase the member of {K-3, K-2}, if any. This loses at most one
class in every star, so each weight decreases by at most a factor of two.
-/

namespace SendovEmptyArc

private def rot (L t x : ℕ) : ℕ := if x < t then x + L - t else x - t

private lemma rot_lt {L t x : ℕ} (ht : t ≤ L) (hx : x < L) :
    rot L t x < L := by
  unfold rot
  split <;> omega

private lemma rot_inj {L t x y : ℕ} (ht : t ≤ L) (hx : x < L) (hy : y < L)
    (e : rot L t x = rot L t y) : x = y := by
  unfold rot at e
  split_ifs at e <;> omega

private lemma rem_cases {L x : ℕ} (hx : x < 2*L) :
    x % L = if x < L then x else x-L := by
  split
  · next h => exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma turn_if {L x y : ℕ} (hx : x < L) (hy : y < L) :
    (x+L-y)%L = if x < y then x+L-y else x-y := by
  rw [rem_cases (by omega)]
  split_ifs <;> omega

private lemma rot_turn {L t x y : ℕ} (ht : t ≤ L) (hx : x < L) (hy : y < L) :
    (rot L t x + L - rot L t y) % L = (x + L - y) % L := by
  rw [turn_if (rot_lt ht hx) (rot_lt ht hy), turn_if hx hy]
  unfold rot
  split_ifs <;> omega

private lemma rot_proj {K t x : ℕ} (ht : t ≤ K) (hx : x < 2*K) :
    rot (2*K) t x % K = rot K t (x%K) := by
  rw [rem_cases (rot_lt (by omega : t ≤ 2*K) hx), rem_cases hx]
  unfold rot
  split_ifs <;> omega

private lemma rot_opp {K t x y : ℕ} (ht : t ≤ K) (hx : x < 2*K) (hy : y < 2*K)
    (h : x+K = y ∨ y+K = x) :
    rot (2*K) t x+K = rot (2*K) t y ∨ rot (2*K) t y+K = rot (2*K) t x := by
  unfold rot
  split_ifs <;> omega

private lemma end_gap {K c : ℕ} (hk : 7 ≤ K) (hc : c < K) :
    ∃ t ≤ K, ∀ x < K, x ≠ c → x ≠ (c+1)%K → x ≠ (c+2)%K → rot K t x < K-3 := by
  refine ⟨(c+3)%K, (Nat.mod_lt _ (by omega)).le, ?_⟩
  intro x hx a b d
  rw [rem_cases (by omega : c+1 < 2*K)] at b
  rw [rem_cases (by omega : c+2 < 2*K)] at d
  rw [rem_cases (by omega : c+3 < 2*K)]
  unfold rot
  split_ifs at * <;> omega

private def cut (K x : ℕ) := if x < K then x else x-2

private lemma cut_ok {K M x : ℕ} (hM : M = K-2) (hk : 7 ≤ K) (hx : x < 2*K)
    (gx : x % K < K-3) : cut K x < 2*M ∧ cut K x % M = x % K := by
  rw [rem_cases hx] at gx ⊢
  have hh : cut K x < 2*M := by unfold cut; split_ifs at * <;> omega
  refine ⟨hh, ?_⟩
  rw [rem_cases hh]
  unfold cut
  split_ifs at * <;> omega

private lemma cut_opp {K M x y : ℕ} (hM : M = K-2) (hk : 7 ≤ K)
    (hx : x < 2*K) (hy : y < 2*K) (h : x+K = y ∨ y+K = x) :
    cut K x+M = cut K y ∨ cut K y+M = cut K x := by
  unfold cut
  split_ifs <;> omega

private lemma cut_turn {K M x y : ℕ} (hM : M = K-2) (hk : 7 ≤ K)
    (hx : x < 2*K) (hy : y < 2*K) (gx : x % K < K-3) (gy : y % K < K-3) :
    (2 ≤ (x+2*K-y)%(2*K) ∧ (x+2*K-y)%(2*K) ≤ K →
      2 ≤ (cut K x+2*M-cut K y)%(2*M) ∧ (cut K x+2*M-cut K y)%(2*M) ≤ M) ∧
    (K ≤ (x+2*K-y)%(2*K) ∧ (x+2*K-y)%(2*K)+2 ≤ 2*K →
      M ≤ (cut K x+2*M-cut K y)%(2*M) ∧ (cut K x+2*M-cut K y)%(2*M)+2 ≤ 2*M) := by
  rw [turn_if hx hy, turn_if (cut_ok hM hk hx gx).1 (cut_ok hM hk hy gy).1]
  rw [rem_cases hx] at gx
  rw [rem_cases hy] at gy
  unfold cut
  split_ifs at * <;> omega

open Finset

private abbrev apart (K i j : ℕ) :=
  2 ≤ min ((i+K-j)%K) ((j+K-i)%K)

private lemma rot_apart {K t i j : ℕ} (ht : t ≤ K) (hi : i < K) (hj : j < K)
    (h : apart K i j) : apart K (rot K t i) (rot K t j) := by
  unfold apart
  rw [rot_turn ht hi hj, rot_turn ht hj hi]
  exact h

private lemma apart_cut {K M i j : ℕ} (hM : M = K-2) (hk : 7 ≤ K)
    (hi : i < M) (hj : j < M) (a : i+1=M → j ≠ 0) (b : j+1=M → i ≠ 0)
    (h : apart K i j) : apart M i j := by
  unfold apart at *
  rw [turn_if (by omega : i < K) (by omega : j < K),
    turn_if (by omega : j < K) (by omega : i < K)] at h
  rw [turn_if hi hj, turn_if hj hi]
  split_ifs at * <;> omega

private lemma end_apart {K i : ℕ} (hk : 7 ≤ K) (hi : i < K) (h : apart K (K-1) i) :
    0 < i ∧ i < K-2 := by
  unfold apart at h
  rw [turn_if (by omega : K-1 < K) hi, turn_if hi (by omega : K-1 < K)] at h
  split_ifs at h <;> omega

private lemma pack_cut {K M : ℕ} (hM : M = K-2) (hk : 7 ≤ K)
    (X : Finset ℕ) (bd : ∀ i ∈ X, i < K)
    (sep : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → apart K i j) :
    ∃ Y ⊆ X, X.card ≤ Y.card + 1 ∧
      ∀ i ∈ Y, i < M ∧ (i+1=M → K-1 ∈ X) := by
  have pick (a : ℕ) (ha : ∀ i ∈ X, i ≠ a → i < M ∧ (i+1=M → K-1 ∈ X)) :
      ∃ Y ⊆ X, X.card ≤ Y.card + 1 ∧
        ∀ i ∈ Y, i < M ∧ (i+1=M → K-1 ∈ X) := by
    refine ⟨X.erase a, erase_subset _ _, ?_, ?_⟩
    · by_cases h : a ∈ X
      · exact (card_erase_add_one h).ge
      · rw [erase_eq_of_notMem h]; omega
    · intro i hi
      exact ha i (mem_erase.mp hi).2 (mem_erase.mp hi).1
  by_cases a : K-1 ∈ X
  · apply pick (K-1)
    intro i hi ne
    have := end_apart hk (bd i hi) (sep _ a i hi ne.symm)
    exact ⟨by omega, fun _ => a⟩
  by_cases b : K-2 ∈ X
  · apply pick (K-2)
    intro i hi ne
    have bo := bd i hi
    have ni : i ≠ K-1 := by rintro rfl; contradiction
    have h := sep _ b i hi ne.symm
    unfold apart at h
    rw [turn_if (by omega : K-2 < K) bo] at h
    split_ifs at h <;> omega
  · apply pick (K-3)
    intro i hi ne
    have bo := bd i hi
    have ni : i ≠ K-1 := by rintro rfl; contradiction
    have nj : i ≠ K-2 := by rintro rfl; contradiction
    omega

private abbrev packs {N : ℕ} (K : ℕ) (P : Finset (Fin N)) (v : Fin N)
    (d : Fin N → Fin N → ℕ) :=
  (((Finset.range K).filter (fun i => ∀ w ∈ P, w ≠ v →
    2 ≤ min ((i+K-d v w%K)%K) ((d v w%K+K-i)%K))).powerset.filter
    (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i+K-j)%K) ((j+K-i)%K)))

private lemma weight {K M N t : ℕ} (hM : M = K-2) (hk : 7 ≤ K) (ht : t ≤ K)
    (P : Finset (Fin N)) (v : Fin N) (d f : Fin N → Fin N → ℕ)
    (low : ∀ w ∈ P, w ≠ v → f v w % M < K-3)
    (proj : ∀ w ∈ P, w ≠ v → f v w % M = rot K t (d v w % K)) :
    (packs K P v d).sup card ≤ (packs M P v f).sup card + 1 := by
  apply Finset.sup_le
  intro X hx
  obtain ⟨s,a⟩ := mem_filter.mp hx
  have bx (i : ℕ) (hi : i ∈ X) := mem_filter.mp ((mem_powerset.mp s) hi)
  have bd (i : ℕ) (hi : i ∈ X) : i < K := mem_range.mp (bx i hi).1
  let R := X.image (rot K t)
  have c : R.card = X.card :=
    card_image_of_injOn (fun i hi j hj h => rot_inj ht (bd i hi) (bd j hj) h)
  have rb (i : ℕ) (hi : i ∈ R) : i < K := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact rot_lt ht (bd x hx)
  have rs (i : ℕ) (hi : i ∈ R) (j : ℕ) (hj : j ∈ R) (ne : i ≠ j) : apart K i j := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    exact rot_apart ht (bd x hx) (bd y hy) (a x hx y hy (ne ∘ congrArg _))
  have free (i : ℕ) (hi : i ∈ R) (w : Fin N) (hw : w ∈ P) (ne : w ≠ v) :
      apart K i (f v w % M) := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    rw [proj w hw ne]
    exact rot_apart ht (bd x hx) (Nat.mod_lt _ (by omega)) ((bx x hx).2 w hw ne)
  obtain ⟨Y,sub,sz,good⟩ := pack_cut hM hk R rb rs
  have nz (i : ℕ) (hi : i ∈ Y) (last : K-1 ∈ R) : i ≠ 0 := by
    have := (good i hi).1
    exact (end_apart hk (rb _ (sub hi)) (rs _ last _ (sub hi) (by omega))).1.ne'
  have hy : Y ∈ packs M P v f := by
    apply mem_filter.mpr
    constructor
    · apply mem_powerset.mpr
      intro i hi
      refine mem_filter.mpr ⟨mem_range.mpr (good i hi).1, ?_⟩
      intro w hw ne
      have l := low w hw ne
      apply apart_cut hM hk (good i hi).1 (by omega) _ (by omega) (free i (sub hi) w hw ne)
      intro e
      exact (end_apart hk (by omega) (free _ ((good i hi).2 e) w hw ne)).1.ne'
    · intro i hi j hj ne
      exact apart_cut hM hk (good i hi).1 (good j hj).1
        (fun e => nz j hj ((good i hi).2 e)) (fun e => nz i hi ((good j hj).2 e))
        (rs _ (sub hi) _ (sub hj) ne)
  rw [← c]
  exact sz.trans (Nat.add_le_add_right (Finset.le_sup hy) 1)

end SendovEmptyArc

open SendovEmptyArc

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2.H3 := by
  intro K M N hM hk d P _ bd opp tr gap
  obtain ⟨c,hc,empty⟩ := gap
  obtain ⟨t,ht,rotated⟩ := end_gap hk hc
  let g (x y : Fin N) := rot (2*K) t (d x y)
  let f (x y : Fin N) := if x = y then 0 else cut K (g x y)
  have gr (x) (hx : x ∈ P) (y) (hy : y ∈ P) : g x y < 2*K :=
    rot_lt (by omega) (bd x hx y hy)
  have gp (x) (hx : x ∈ P) (y) (hy : y ∈ P) :
      g x y % K = rot K t (d x y % K) :=
    rot_proj ht (bd x hx y hy)
  have gg (x) (hx : x ∈ P) (y) (hy : y ∈ P) (ne : x ≠ y) : g x y % K < K-3 := by
    obtain ⟨u,v,w⟩ := empty x hx y hy ne
    rw [gp x hx y hy]
    exact rotated _ (Nat.mod_lt _ (by omega)) u v w
  have ok (x) (hx : x ∈ P) (y) (hy : y ∈ P) (ne : x ≠ y) :
      f x y < 2*M ∧ f x y % M = g x y % K := by
    rw [show f x y = cut K (g x y) from if_neg ne]
    exact cut_ok hM hk (gr x hx y hy) (gg x hx y hy ne)
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    by_cases ne : x = y
    · simp [f, ne]; omega
    · exact (ok x hx y hy ne).1
  · intro x hx y hy ne
    simp only [f, if_neg ne, if_neg ne.symm]
    exact cut_opp hM hk (gr y hy x hx) (gr x hx y hy)
      (rot_opp ht (bd y hy x hx) (bd x hx y hy) (opp x hx y hy ne))
  · intro x hx y hy z hz xy yz xz
    have A := cut_turn hM hk (gr y hy z hz) (gr x hx y hy)
      (gg y hy z hz yz) (gg x hx y hy xy)
    have B := cut_turn hM hk (gr z hz x hx) (gr y hy z hz)
      (gg z hz x hx xz.symm) (gg y hy z hz yz)
    have C := cut_turn hM hk (gr x hx y hy) (gr z hz x hx)
      (gg x hx y hy xy) (gg z hz x hx xz.symm)
    have hu : t ≤ 2*K := by omega
    have u := tr x hx y hy z hz xy yz xz
    simp only [f, if_neg xy, if_neg yz, if_neg xz.symm]
    simp only [g, rot_turn hu (bd y hy z hz) (bd x hx y hy)] at A
    simp only [g, rot_turn hu (bd z hz x hx) (bd y hy z hz)] at B
    simp only [g, rot_turn hu (bd x hx y hy) (bd z hz x hx)] at C
    rcases u with ⟨a,b,c,d,e,l⟩|⟨a,b,c,d,e,l⟩
    · exact Or.inl ⟨(A.1 ⟨a,b⟩).1,(A.1 ⟨a,b⟩).2,(B.1 ⟨c,d⟩).1,(B.1 ⟨c,d⟩).2,C.1 ⟨e,l⟩⟩
    · exact Or.inr ⟨(A.2 ⟨a,b⟩).1,(A.2 ⟨a,b⟩).2,(B.2 ⟨c,d⟩).1,(B.2 ⟨c,d⟩).2,C.2 ⟨e,l⟩⟩
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v hv
    have h := weight hM hk ht P v d f
      (fun w hw ne => (ok v hv w hw ne.symm).2.trans_lt (gg v hv w hw ne.symm))
      (fun w hw ne => (ok v hv w hw ne.symm).2.trans (gp v hv w hw))
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) h
