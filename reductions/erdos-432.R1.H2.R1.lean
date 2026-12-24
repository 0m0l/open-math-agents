import OMAReductions.R_erdos_432_R1

-- Reduction erdos-432.R1.H2.R1 of step erdos-432.R1.H2
-- Credit: @minimumnz

namespace OMA.R_erdos_432_R1_H2_R1

open Filter Finset OMA.S_erdos_432
open scoped Topology Pointwise

/- Based on the block insertion construction of S. Lee, Erdős 432,
https://github.com/lsngchl/Erdos432 (2026-06-23), sections 3 and 5.
Here we use a fixed power scale per finite shift set, alternating the two
sides of the grid. Thus no separate CRT extension of the columns is needed. -/

-- Sieve input. For each admissible tuple of shifts some fixed power scale
-- suffices to find many translates free of prime factors up to y cubed.
def H1 : Prop :=
  ∀ H : Finset ℕ, 1 < H.card →
    (∀ p : ℕ, p.Prime → ∃ a : ℕ, ∀ h ∈ H, ¬ p ∣ a+h) →
    ∃ d : ℕ, 4 ≤ d ∧ ∃ᶠ y : ℕ in atTop, ∃ C : Finset ℕ,
      y^d ≤ C.card * y ∧
      ∀ x ∈ C, y < x ∧ ∀ h ∈ H, x+h ≤ y^d ∧
        ∀ p : ℕ, p.Prime → p ∣ x+h → y^3 < p

-- Finite packing. After choosing one row only a bounded number of large
-- primes per entry can conflict with future rows.
def H2 : Prop :=
  ∀ H : Finset ℕ, 1 < H.card → ∀ d : ℕ, 4 ≤ d →
    ∀ᶠ y : ℕ in atTop, ∀ C : Finset ℕ, y^d ≤ C.card * y →
      (∀ x ∈ C, y < x ∧ ∀ h ∈ H, x+h ≤ y^d ∧
        ∀ p : ℕ, p.Prime → p ∣ x+h → y^3 < p) →
      ∃ U : Finset ℕ, U ⊆ C ∧ y ≤ U.card ∧
        ∀ x ∈ U, ∀ h ∈ H, ∀ z ∈ U, ∀ k ∈ H,
          x ≠ z ∨ h ≠ k → Nat.Coprime (x+h) (z+k)

lemma small (F : ℕ → ℝ) (hF : ∀ n, 1 ≤ F n)
    (lim : Tendsto (fun x : ℕ => Real.log (F x) / Real.log x) atTop (𝓝 0))
    (d : ℕ) (hd : 4 ≤ d) : ∀ᶠ y : ℕ in atTop, F (y^d) ≤ y := by
  have pd : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (one_div_pos.mpr pd)))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 2] with y hy hy2
  have hy' : (1:ℝ) < y := by exact_mod_cast (by omega : 1 < y)
  have hf : 0 < F (y^d) := lt_of_lt_of_le zero_lt_one (hF _)
  have h := hN (y^d) (hy.trans (Nat.le_self_pow (by omega) y))
  rw [Nat.cast_pow, Real.log_pow, div_lt_iff₀ (mul_pos pd (Real.log_pos hy'))] at h
  rw [← mul_assoc, one_div, inv_mul_cancel₀ pd.ne', one_mul] at h
  exact ((Real.log_lt_log_iff hf (by linarith)).mp h).le

variable {P : Finset ℕ → Finset ℕ → Prop}
  (spec : ∀ A B, P A B ↔ 1 < A.card ∧ 1 < B.card ∧ 0 ∉ A ∧ 0 ∉ B ∧
    ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ A, ∀ d ∈ B, a ≠ c ∨ b ≠ d → Nat.Coprime (a+b) (c+d))

include spec in
lemma swapGrid {A B} (h : P A B) : P B A := by
  obtain ⟨ha,hb,za,zb,hc⟩ := (spec _ _).mp h
  refine (spec _ _).mpr ⟨hb,ha,zb,za,?_⟩
  intro b ib a ia d id c ic hd
  rw [add_comm b, add_comm d]
  exact hc a ia b ib c ic d id hd.symm

include spec in
lemma extendGrid (sieve : H1) (pack : H2) (F : ℕ → ℝ) (hF : ∀ n, 1 ≤ F n)
    (lim : Tendsto (fun x : ℕ => Real.log (F x) / Real.log x) atTop (𝓝 0))
    {A B} (hg : P A B) (N : ℕ) :
    ∃ A' : Finset ℕ, A ⊆ A' ∧ P A' B ∧ (∃ a ∈ A', N < a) ∧
      ∃ n ≥ N, F n ≤ (S A' B n : ℝ) := by
  obtain ⟨ha,hb,za,zb,hc⟩ := (spec _ _).mp hg
  have avoid (p : ℕ) (hp : p.Prime) : ∃ a : ℕ, ∀ b ∈ B, ¬p ∣ a+b := by
    obtain ⟨a,ia,c,ic,ne⟩ := one_lt_card.mp ha
    by_contra! h
    obtain ⟨b,ib,hb'⟩ := h a
    obtain ⟨d,id,hd'⟩ := h c
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hb',hd'⟩ (hc a ia b ib c ic d id (.inl ne))
  obtain ⟨d,hd,hy⟩ := sieve B hb avoid
  obtain ⟨y,⟨C,hC,hrough⟩,hp,hsmall,hN,hlarge⟩ := ((hy.and_eventually
    ((pack B hb d hd).and ((small F hF lim d hd).and
      ((eventually_ge_atTop (N+1)).and (eventually_ge_atTop (A.sup id + B.sup id)))))).exists)
  obtain ⟨U,sub,size,hU⟩ := hp C hC hrough
  have cross (a : ℕ) (ia : a ∈ A) (b : ℕ) (ib : b ∈ B)
      (x : ℕ) (ix : x ∈ U) (k : ℕ) (ik : k ∈ B) : Nat.Coprime (a+b) (x+k) := by
    apply Nat.coprime_of_dvd
    intro p hpr hpa hpx
    have h1 : a ≤ A.sup id := le_sup (f := id) ia
    have h2 : b ≤ B.sup id := le_sup (f := id) ib
    have h3 := (hrough x (sub ix)).2 k ik
    have h4 := h3.2 p hpr hpx
    have h5 := Nat.le_of_dvd (by have : a ≠ 0 := fun e => za (e ▸ ia); omega : 0 < a+b) hpa
    have h6 := Nat.le_self_pow (by decide : 3 ≠ 0) y
    omega
  refine ⟨A ∪ U, subset_union_left, (spec _ _).mpr ⟨ha.trans_le (card_le_card subset_union_left),hb,?_,zb,?_⟩,?_,?_⟩
  · intro h
    rcases mem_union.mp h with i | i
    · exact za i
    · exact (Nat.not_lt_zero _) (hrough 0 (sub i)).1
  · intro a ia b ib c ic k ik diff
    rcases mem_union.mp ia with ia|ia <;> rcases mem_union.mp ic with ic|ic
    · exact hc a ia b ib c ic k ik diff
    · exact cross a ia b ib c ic k ik
    · exact (cross c ic k ik a ia b ib).symm
    · exact hU a ia b ib c ic k ik diff
  · obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < U.card)
    exact ⟨x,mem_union_right _ hx,lt_trans hN (hrough x (sub hx)).1⟩
  · obtain ⟨b,ib⟩ := card_pos.mp (by omega : 0 < B.card)
    refine ⟨y^d, le_trans (by omega : N ≤ y) (Nat.le_self_pow (by omega) _), hsmall.trans ?_⟩
    have hs : (↑(U.image (· + b)) : Set ℕ) ⊆
        ((↑(A ∪ U) : Set ℕ) + (B : Set ℕ)) ∩ Set.Icc 1 (y^d) := by
      intro w hw
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
      have hx' := hrough x (sub hx)
      exact ⟨Set.mem_add.mpr ⟨x,mem_union_right _ hx,b,ib,rfl⟩, by have := hx'.1; omega, (hx'.2 b ib).1⟩
    have hcard := Set.ncard_le_ncard hs ((Set.finite_Icc _ _).subset Set.inter_subset_right)
    rw [Set.ncard_coe_finset, card_image_of_injective _ (add_left_injective b)] at hcard
    exact Nat.cast_le.mpr (size.trans hcard)

lemma Smono {A B C D : Set ℕ} (h : A ⊆ C) (g : B ⊆ D) (n : ℕ) :
    S A B n ≤ S C D n := by
  apply Set.ncard_le_ncard _ ((Set.finite_Icc _ _).subset Set.inter_subset_right)
  intro x hx
  obtain ⟨a,ha,b,hb,eq⟩ := Set.mem_add.mp hx.1
  exact ⟨Set.mem_add.mpr ⟨a,h ha,b,g hb,eq⟩,hx.2⟩

include spec in
lemma glue (sieve : H1) (pack : H2) (F : ℕ → ℝ) (hF : ∀ n, 1 ≤ F n)
    (lim : Tendsto (fun x : ℕ => Real.log (F x) / Real.log x) atTop (𝓝 0))
    (seed : ∃ A B, P A B) :
    ∃ A B : Set ℕ, Admissible A B ∧ ∃ᶠ x : ℕ in atTop, F x ≤ (S A B x : ℝ) := by
  let T := {q : Finset ℕ × Finset ℕ // P q.1 q.2}
  have step (N : ℕ) (q : T) : ∃ r : T,
      q.val.1 ⊆ r.val.1 ∧ q.val.2 ⊆ r.val.2 ∧
      (∃ a ∈ r.val.1, N < a) ∧ (∃ b ∈ r.val.2, N < b) ∧
      ∃ n ≥ N, F n ≤ (S r.val.1 r.val.2 n : ℝ) := by
    obtain ⟨A,hA,hg,ga,n,hn,bound⟩ := extendGrid spec sieve pack F hF lim q.property N
    obtain ⟨B,hB,hg',gb,_⟩ := extendGrid spec sieve pack F hF lim (swapGrid spec hg) N
    exact ⟨⟨(A,B),swapGrid spec hg'⟩,hA,hB,ga,gb,n,hn,
      bound.trans (Nat.cast_le.mpr (Smono (Set.Subset.refl _) (coe_subset.mpr hB) _))⟩
  choose next hnext using step
  obtain ⟨a,b,h⟩ := seed
  let f : ℕ → T := Nat.rec ⟨(a,b),h⟩ next
  let A (i : ℕ) : Set ℕ := (f i).val.1
  let B (i : ℕ) : Set ℕ := (f i).val.2
  have ma : Monotone A := monotone_nat_of_le_succ fun i => coe_subset.mpr (hnext i (f i)).1
  have mb : Monotone B := monotone_nat_of_le_succ fun i => coe_subset.mpr (hnext i (f i)).2.1
  refine ⟨⋃ i, A i, ⋃ i, B i, ⟨?_,?_,?_,?_,?_⟩,frequently_atTop.mpr ?_⟩
  · apply Set.infinite_of_not_bddAbove
    rintro ⟨N,hN⟩
    obtain ⟨x,hx,gt⟩ := (hnext N (f N)).2.2.1
    exact gt.not_ge (hN (Set.mem_iUnion.mpr ⟨N+1,hx⟩))
  · apply Set.infinite_of_not_bddAbove
    rintro ⟨N,hN⟩
    obtain ⟨x,hx,gt⟩ := (hnext N (f N)).2.2.2.1
    exact gt.not_ge (hN (Set.mem_iUnion.mpr ⟨N+1,hx⟩))
  · intro hz
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hz
    exact ((spec _ _).mp (f n).property).2.2.1 hn
  · intro hz
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hz
    exact ((spec _ _).mp (f n).property).2.2.2.1 hn
  · intro x hx y hy ne
    obtain ⟨u,hu,v,hv,rfl⟩ := Set.mem_add.mp hx
    obtain ⟨w,hw,z,hz,rfl⟩ := Set.mem_add.mp hy
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hu
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hv
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hw
    obtain ⟨l,hl⟩ := Set.mem_iUnion.mp hz
    let n := i+j+k+l
    apply ((spec _ _).mp (f n).property).2.2.2.2 u (ma (show i ≤ n by unfold n; omega) hi)
      v (mb (show j ≤ n by unfold n; omega) hj) w (ma (show k ≤ n by unfold n; omega) hk)
      z (mb (show l ≤ n by unfold n; omega) hl)
    omega
  · intro N
    obtain ⟨n,hn,bound⟩ := (hnext N (f N)).2.2.2.2
    exact ⟨n,hn,bound.trans (Nat.cast_le.mpr (Smono
      (Set.subset_iUnion A (N+1)) (Set.subset_iUnion B (N+1)) n))⟩

theorem main : H1 → H2 → OMA.R_erdos_432_R1.H2 := by
  intro sieve pack F hF lim
  let G (A B : Finset ℕ) := 1 < A.card ∧ 1 < B.card ∧ 0 ∉ A ∧ 0 ∉ B ∧
    ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ A, ∀ d ∈ B, a ≠ c ∨ b ≠ d → Nat.Coprime (a+b) (c+d)
  apply glue (P := G) (fun _ _ => Iff.rfl) sieve pack F hF lim
  refine ⟨{1,3},{4,10},?_⟩
  simp [G, Nat.Coprime]

end OMA.R_erdos_432_R1_H2_R1
