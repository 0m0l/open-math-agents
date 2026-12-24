import OMAReductions.R_mo_314983_R2

-- Step mo-314983.R2.H1: hypothesis H1 of reduction mo-314983.R2
-- Credit: @minimumnz

/-! Assign integer residues (i,i²) modulo a prime above the vertex count.
Scale and round the given drawing subject to these residues. The rescaled
drawings converge, so disjoint closed edges stay disjoint by compactness.
General position handles every other possible new incidence. -/
open Filter Topology OMA.S_mo_314983

lemma parabola {n P : ℕ} (hn : n ≤ P) (hp : P.Prime)
    (A : Fin n → Fin 2 → ℤ) :
    let B (i : Fin n) (c : Fin 2) := (P:ℤ)*A i c + (i.val:ℤ)^(c.val+1)
    (∀ i j, i ≠ j → (B i 0 : ℚ) ≠ B j 0) ∧
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      ((B j 0:ℚ)-B i 0)*((B k 1:ℚ)-B i 1)-((B j 1:ℚ)-B i 1)*((B k 0:ℚ)-B i 0) ≠ 0 := by
  intro B
  let _ : Fact P.Prime := ⟨hp⟩
  have diff (i j : Fin n) (h : i ≠ j) : (i.val : ZMod P) ≠ (j.val : ZMod P) := by
    intro eq
    apply h
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hn),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hn)] using congrArg ZMod.val eq
  have h0 (i : Fin n) : (B i 0 : ZMod P) = (i.val : ZMod P) := by
    simp [B]
  have h1 (i : Fin n) : (B i 1 : ZMod P) = (i.val : ZMod P)^2 := by
    norm_num [B,ZMod.natCast_self]
  constructor
  · intro i j ne eq
    have he : B i 0 = B j 0 := by exact_mod_cast eq
    apply diff i j ne
    rw [← h0,← h0,he]
  · intro i j k ij ik jk eq
    have he : (B j 0-B i 0)*(B k 1-B i 1)-(B j 1-B i 1)*(B k 0-B i 0) = 0 := by
      exact_mod_cast eq
    have hh := congrArg (Int.cast (R:=ZMod P)) he
    push_cast at hh
    simp only [h0,h1] at hh
    apply mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (diff j i ij.symm))
      (sub_ne_zero.mpr (diff k i ik.symm))) (sub_ne_zero.mpr (diff k j jk.symm))
    linear_combination hh

lemma approxReal (x c : ℝ) (P : ℝ) (hP : 0 < P) :
    Tendsto (fun m : ℕ => ((m:ℝ)*P)⁻¹ * (P*⌊(m:ℝ)*x⌋+c)) atTop (𝓝 x) := by
  have aux (u : ℝ) : Tendsto (fun m : ℕ => x + u/(m:ℝ)) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x:=x)).add
      ((tendsto_const_nhds (x:=u)).div_atTop tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (aux (c/P-1)) (aux (c/P))
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : 0 < (m:ℝ) := by positivity
    field_simp
    linarith [mul_lt_mul_of_pos_left (Int.lt_floor_add_one (x*(m:ℝ))) hP]
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : 0 < (m:ℝ) := by positivity
    field_simp
    linarith [mul_le_mul_of_nonneg_left (Int.floor_le ((m:ℝ)*x)) hP.le]

lemma approx {n P : ℕ} (p : Fin n → Plane) (hp : 0 < P) :
    let B (m : ℕ) (i : Fin n) (c : Fin 2) := (P:ℤ)*⌊(m:ℝ)*p i c⌋ + (i.val:ℤ)^(c.val+1)
    let pos (a : Fin 2 → ℤ) : Plane := WithLp.toLp 2 fun c => ((a c : ℚ) : ℝ)
    Tendsto (fun m : ℕ => fun i => ((m:ℝ)*P)⁻¹ • pos (B m i)) atTop (𝓝 p) := by
  intro B pos
  apply tendsto_pi_nhds.mpr
  intro i
  have hh : Tendsto (fun m : ℕ => fun c : Fin 2 =>
      ((m:ℝ)*P)⁻¹ * ((B m i c : ℚ) : ℝ)) atTop (𝓝 (fun c => p i c)) := by
    apply tendsto_pi_nhds.mpr
    intro c
    dsimp [B]
    push_cast
    exact approxReal _ _ _ (by positivity)
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).tendsto _).comp hh

lemma stable {n : ℕ} (p : Fin n → Plane) (q : ℕ → Fin n → Plane) (r : ℕ → ℝ)
    (ht : Tendsto (fun m i => r m • q m i) atTop (𝓝 p)) (i j k l : Fin n)
    (hs : ∀ a b : Set.Icc (0:ℝ) 1,
      (1-a.val) • p i + a.val • p j ≠ (1-b.val) • p k + b.val • p l) :
    ∀ᶠ m in atTop, ¬ (openSegment ℝ (q m i) (q m j) ∩
                        openSegment ℝ (q m k) (q m l)).Nonempty := by
  let I := Set.Icc (0:ℝ) 1
  let S := {u : (Fin n → Plane) × I × I |
    (1-u.2.1.val) • u.1 i + u.2.1.val • u.1 j =
    (1-u.2.2.val) • u.1 k + u.2.2.val • u.1 l}
  have hS : IsClosed S := isClosed_eq (by fun_prop) (by fun_prop)
  have hc : IsClosed (Prod.fst '' S) := isClosedMap_fst_of_compactSpace _ hS
  have hn : p ∈ (Prod.fst '' S)ᶜ := by
    rintro ⟨⟨v,a,b⟩,hv,eq⟩
    change v = p at eq
    subst v
    exact hs a b hv
  filter_upwards [ht.eventually (hc.isOpen_compl.eventually_mem hn)] with m hm
  rw [openSegment_eq_image,openSegment_eq_image]
  rintro ⟨_,⟨a,ha,rfl⟩,b,hb,e⟩
  apply hm
  refine ⟨⟨_,⟨a,ha.1.le,ha.2.le⟩,⟨b,hb.1.le,hb.2.le⟩⟩,?_,rfl⟩
  change (1-a) • r m • q m i + a • r m • q m j =
    (1-b) • r m • q m k + b • r m • q m l
  simpa only [smul_add,smul_comm (r m)] using congrArg (fun x : Plane => r m • x) e.symm

lemma pair {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → Plane}
    (hp : IsOnePlaneDrawing G p) {i j k l : Fin n}
    (ij : G.Adj i j) (kl : G.Adj k l)
    (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l)
    (hd : ¬ (openSegment ℝ (p i) (p j) ∩ openSegment ℝ (p k) (p l)).Nonempty)
    (a b : Set.Icc (0:ℝ) 1) :
    (1-a.val) • p i + a.val • p j ≠ (1-b.val) • p k + b.val • p l := by
  have ends (u v : Fin n) (t : Set.Icc (0:ℝ) 1) :
      let x := (1-t.val) • p u + t.val • p v
      x = p u ∨ x = p v ∨ x ∈ openSegment ℝ (p u) (p v) := by
    intro x
    rcases t.property.1.eq_or_lt with h|h
    · left; simp [x,← h]
    rcases t.property.2.eq_or_lt with h'|h'
    · right;left;simp [x,h']
    · right;right
      exact ⟨_,_,sub_pos.mpr h',h,sub_add_cancel _ _,rfl⟩
  have e1 : ∀ u, p u ∉ openSegment ℝ (p i) (p j) :=
    fun u hu => Set.disjoint_left.mp (hp.2 s(i,j) ij).1 hu ⟨u,rfl⟩
  have e2 : ∀ u, p u ∉ openSegment ℝ (p k) (p l) :=
    fun u hu => Set.disjoint_left.mp (hp.2 s(k,l) kl).1 hu ⟨u,rfl⟩
  intro eq
  rcases ends i j a with h|h|h <;> rcases ends k l b with t|t|t
  · exact ik (hp.1 (h.symm.trans (eq.trans t)))
  · exact il (hp.1 (h.symm.trans (eq.trans t)))
  · exact e2 i (by rwa [← h,eq])
  · exact jk (hp.1 (h.symm.trans (eq.trans t)))
  · exact jl (hp.1 (h.symm.trans (eq.trans t)))
  · exact e2 j (by rwa [← h,eq])
  · exact e1 k (by rwa [← t,← eq])
  · exact e1 l (by rwa [← t,← eq])
  · exact hd ⟨_,h,by rwa [eq]⟩

lemma no_new {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → Plane}
    (hp : IsOnePlaneDrawing G p) (q : ℕ → Fin n → Plane) (r : ℕ → ℝ)
    (ht : Tendsto (fun m i => r m • q m i) atTop (𝓝 p)) :
    ∀ᶠ m in atTop, ∀ i j k l, G.Adj i j → G.Adj k l →
      i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      (openSegment ℝ (q m i) (q m j) ∩ openSegment ℝ (q m k) (q m l)).Nonempty →
        (openSegment ℝ (p i) (p j) ∩ openSegment ℝ (p k) (p l)).Nonempty := by
  simp only [eventually_all]
  intro i j k l ij kl ik il jk jl
  by_cases h : (openSegment ℝ (p i) (p j) ∩ openSegment ℝ (p k) (p l)).Nonempty
  · exact Eventually.of_forall fun _ _ => h
  filter_upwards [stable p q r ht i j k l (pair hp ij kl ik il jk jl h)] with m hm
  exact fun e => (hm e).elim

lemma off {n : ℕ} (p : Fin n → Plane) (inj : Function.Injective p)
    (hg : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      (p j 0-p i 0)*(p k 1-p i 1)-(p j 1-p i 1)*(p k 0-p i 0) ≠ 0)
    (i j : Fin n) (h : i ≠ j) :
    Disjoint (openSegment ℝ (p i) (p j)) (Set.range p) := by
  rw [Set.disjoint_left]
  rintro _ hs ⟨k,rfl⟩
  rw [openSegment_eq_image'] at hs
  obtain ⟨t,ht,he⟩ := hs
  have hi : i ≠ k := by
    rintro rfl
    have hh : t • (p j-p i) = 0 := add_left_cancel (he.trans (add_zero _).symm)
    exact h (inj (sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left ht.1.ne')).symm)
  have hj : j ≠ k := by
    rintro rfl
    have hh : (t-1) • (p j-p i) = 0 := by
      rw [sub_smul,one_smul,sub_eq_zero]
      exact eq_sub_of_add_eq' he
    exact h (inj (sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr ht.2.ne))).symm)
  apply hg i j k h hi hj
  rw [← he]
  simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  ring

lemma adjacent (a b c : Plane)
    (h : (b 0-a 0)*(c 1-a 1)-(b 1-a 1)*(c 0-a 0) ≠ 0) :
    ¬ (openSegment ℝ a b ∩ openSegment ℝ a c).Nonempty := by
  rw [openSegment_eq_image',openSegment_eq_image']
  rintro ⟨_,⟨t,ht,rfl⟩,s,_,he⟩
  have eq (i : Fin 2) : s*(c i-a i) = t*(b i-a i) := by
    simpa only [PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul] using
      congrArg (fun q : Plane => q i) (add_left_cancel he)
  apply mul_ne_zero ht.1.ne' h
  linear_combination (c 0-a 0)*eq 1 - (c 1-a 1)*eq 0

lemma independent {n : ℕ} (q : Fin n → Plane)
    (hg : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      (q j 0-q i 0)*(q k 1-q i 1)-(q j 1-q i 1)*(q k 0-q i 0) ≠ 0)
    {i j k l : Fin n} (ij : i ≠ j) (kl : k ≠ l)
    (hne : s(k,l) ≠ s(i,j))
    (hc : (openSegment ℝ (q i) (q j) ∩ openSegment ℝ (q k) (q l)).Nonempty) :
    i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l := by
  rw [Ne,Sym2.eq_iff] at hne
  refine ⟨?_,?_,?_,?_⟩
  · rintro rfl
    exact adjacent _ _ _ (hg i j l ij kl (by grind)) hc
  · rintro rfl
    rw [openSegment_symm ℝ (q k) (q i)] at hc
    exact adjacent _ _ _ (hg i j k ij kl.symm (by grind)) hc
  · rintro rfl
    rw [openSegment_symm ℝ (q i) (q j)] at hc
    exact adjacent _ _ _ (hg j i l ij.symm kl (by grind)) hc
  · rintro rfl
    rw [openSegment_symm ℝ (q i) (q j),openSegment_symm ℝ (q k) (q j)] at hc
    exact adjacent _ _ _ (hg j i k ij.symm kl.symm (by grind)) hc

theorem OMA.solution : OMA.R_mo_314983_R2.H1 := by
  unfold OMA.R_mo_314983_R2.H1
  intro pos ori gen n G p hp
  obtain ⟨P,hn,hP⟩ := Nat.exists_infinite_primes n
  let B (m : ℕ) (i : Fin n) (c : Fin 2) := (P:ℤ)*⌊(m:ℝ)*p i c⌋ + (i.val:ℤ)^(c.val+1)
  obtain ⟨m,hm⟩ := (no_new hp (fun m => pos ∘ B m)
    (fun m => ((m:ℝ)*P)⁻¹) (approx p hP.pos)).exists
  have hg : gen (B m) := parabola hn hP (fun i c => ⌊(m:ℝ)*p i c⌋)
  let q := pos ∘ B m
  have inj : Function.Injective q := by
    intro i j eq
    by_contra ne
    apply hg.1 i j ne
    have hh := congrArg (fun a : Plane => a 0) eq
    change (((B m i 0 : ℚ) : ℝ)) = ((B m j 0 : ℚ) : ℝ) at hh
    exact_mod_cast hh
  have reg : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      (q j 0-q i 0)*(q k 1-q i 1)-(q j 1-q i 1)*(q k 0-q i 0) ≠ 0 := by
    intro i j k hij hik hjk
    have hh := hg.2 i j k hij hik hjk
    dsimp [q,Function.comp,pos,WithLp.toLp]
    dsimp [ori] at hh
    exact_mod_cast hh
  refine ⟨B m,hg,inj,?_⟩
  intro e
  induction e using Sym2.ind with
  | _ i j =>
    intro hij
    have ij := G.mem_edgeSet.mp hij
    refine ⟨off q inj reg i j ij.ne,Set.ncard_le_one_iff_subsingleton.mpr ?_⟩
    have sub : {f ∈ G.edgeSet | f ≠ s(i,j) ∧ (edgeInterior q s(i,j) ∩ edgeInterior q f).Nonempty} ⊆
        {f ∈ G.edgeSet | f ≠ s(i,j) ∧ (edgeInterior p s(i,j) ∩ edgeInterior p f).Nonempty} := by
      intro f
      induction f using Sym2.ind with
      | _ k l =>
        rintro ⟨hkl,hne,hc⟩
        have kl := G.mem_edgeSet.mp hkl
        obtain ⟨ik,il,jk,jl⟩ := independent q reg ij.ne kl.ne hne hc
        exact ⟨hkl,hne,hm i j k l ij kl ik il jk jl hc⟩
    intro f hf g hgg
    exact Set.ncard_le_one_iff_subsingleton.mp (hp.2 _ hij).2 (sub hf) (sub hgg)
