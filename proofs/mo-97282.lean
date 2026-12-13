import OMAStatements.S_mo_97282

open OMA.S_mo_97282

namespace OMA.P_mo_97282

section GraphHelpers

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]

private def adj (src : A → V) (rev : A → A) (u w : V) : Prop :=
  ∃ a : A, src a = u ∧ src (rev a) = w

private lemma adj_symm {src : A → V} {rev : A → A} (hrev : ∀ a, rev (rev a) = a)
    {u w : V} (h : adj src rev u w) : adj src rev w u := by
  rcases h with ⟨a, ha1, ha2⟩
  exact ⟨rev a, ha2, by rw [hrev, ha1]⟩

private lemma exists_path_len {src : A → V} {rev : A → A}
    {u v : V} (h : Relation.ReflTransGen (adj src rev) u v) :
    ∃ n : ℕ, ∃ p : ℕ → V, p 0 = u ∧ p n = v ∧ ∀ i < n, adj src rev (p i) (p (i + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => u, rfl, rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨n, p, hp0, hpn, hstep⟩
    refine ⟨n + 1, fun i => if i ≤ n then p i else c, ?_, ?_, ?_⟩
    · simp [hp0]
    · simp
    · intro i hi
      by_cases hlt : i < n
      · have h1 : i ≤ n := le_of_lt hlt
        have h2 : i + 1 ≤ n := hlt
        simp only [h1, h2, ↓reduceIte]
        exact hstep i hlt
      · have heq : i = n := by omega
        subst heq
        simp [hpn, hbc]

private noncomputable def dist (root : V) (src : A → V) (rev : A → A)
    (hconn : ∀ v, Relation.ReflTransGen (adj src rev) root v) (v : V) : ℕ := by
  classical
  exact Nat.find (exists_path_len (hconn v))

private lemma dist_root (root : V) (src : A → V) (rev : A → A)
    (hconn : ∀ v, Relation.ReflTransGen (adj src rev) root v) :
    dist root src rev hconn root = 0 := by
  classical
  unfold dist
  rw [Nat.find_eq_zero]
  exact ⟨fun _ => root, rfl, rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩

private lemma dist_eq_zero_iff (root : V) (src : A → V) (rev : A → A)
    (hconn : ∀ v, Relation.ReflTransGen (adj src rev) root v) (v : V) :
    dist root src rev hconn v = 0 ↔ v = root := by
  classical
  constructor
  · intro h
    have hspec := Nat.find_spec (exists_path_len (hconn v))
    rw [show Nat.find (exists_path_len (hconn v)) = 0 from h] at hspec
    rcases hspec with ⟨p, hp0, hpv, _⟩
    exact (hp0.symm.trans hpv).symm
  · intro h
    rw [h]
    exact dist_root root src rev hconn

private lemma dist_spec (root : V) (src : A → V) (rev : A → A)
    (hconn : ∀ v, Relation.ReflTransGen (adj src rev) root v) (v : V) :
    ∃ p : ℕ → V, p 0 = root ∧ p (dist root src rev hconn v) = v ∧
      ∀ i < dist root src rev hconn v, adj src rev (p i) (p (i + 1)) := by
  classical
  unfold dist
  exact Nat.find_spec (exists_path_len (hconn v))

private lemma dist_le_of_path (root : V) (src : A → V) (rev : A → A)
    (hconn : ∀ v, Relation.ReflTransGen (adj src rev) root v) (v : V) (m : ℕ)
    (h : ∃ p : ℕ → V, p 0 = root ∧ p m = v ∧ ∀ i < m, adj src rev (p i) (p (i + 1))) :
    dist root src rev hconn v ≤ m := by
  classical
  unfold dist
  exact Nat.find_min' _ h

private lemma dist_le_succ_of_adj (root : V) (src : A → V) (rev : A → A)
    (hconn : ∀ v, Relation.ReflTransGen (adj src rev) root v)
    {u w : V} (h : adj src rev u w) :
    dist root src rev hconn w ≤ dist root src rev hconn u + 1 := by
  classical
  unfold dist
  apply Nat.find_min'
  rcases Nat.find_spec (exists_path_len (hconn u)) with ⟨p, hp0, hpu, hstep⟩
  set n := Nat.find (exists_path_len (hconn u))
  refine ⟨fun i => if i ≤ n then p i else w, ?_, ?_, ?_⟩
  · simp [hp0]
  · simp
  · intro i hi
    by_cases hlt : i < n
    · have h1 : i ≤ n := le_of_lt hlt
      have h2 : i + 1 ≤ n := hlt
      simp only [h1, h2, ↓reduceIte]
      exact hstep i hlt
    · have heq : i = n := by omega
      subst heq
      simp [hpu, h]

private lemma exists_pred_of_ne_root (root : V) (src : A → V) (rev : A → A)
    (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (adj src rev) root v)
    {v : V} (hv : v ≠ root) :
    ∃ a : A, src a = v ∧ dist root src rev hconn (src (rev a)) + 1 = dist root src rev hconn v := by
  classical
  have hpos : 0 < dist root src rev hconn v := by
    by_contra h
    have h0 : dist root src rev hconn v = 0 := by omega
    exact hv ((dist_eq_zero_iff root src rev hconn v).mp h0)
  rcases dist_spec root src rev hconn v with ⟨p, hp0, hpn, hstep⟩
  set n := dist root src rev hconn v
  have hprev : dist root src rev hconn (p (n - 1)) ≤ n - 1 :=
    dist_le_of_path root src rev hconn _ _ ⟨p, hp0, rfl, fun i hi => hstep i (by omega)⟩
  have hadj : adj src rev (p (n - 1)) v := by
    have h1 := hstep (n - 1) (by omega)
    rwa [show n - 1 + 1 = n by omega, hpn] at h1
  have hge : n ≤ dist root src rev hconn (p (n - 1)) + 1 :=
    dist_le_succ_of_adj root src rev hconn hadj
  rcases adj_symm hrev hadj with ⟨a, ha1, ha2⟩
  refine ⟨a, ha1, ?_⟩
  rw [ha2]
  omega

private lemma nonempty_trees (root : V) (src : A → V) (rev : A → A)
    (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (adj src rev) root v) :
    Nonempty (Trees root src rev) := by
  classical
  let f : V → Option A := fun v =>
    if hv : v = root then none
    else some (Classical.choose (exists_pred_of_ne_root root src rev hrev hconn hv))
  refine ⟨⟨f, ?_, ?_, ?_⟩⟩
  · simp [f]
  · intro v hv
    refine ⟨Classical.choose (exists_pred_of_ne_root root src rev hrev hconn hv), ?_, ?_⟩
    · simp [f, hv]
    · exact (Classical.choose_spec (exists_pred_of_ne_root root src rev hrev hconn hv)).1
  · intro v
    suffices ∀ d : ℕ, ∀ w : V, dist root src rev hconn w = d →
        ∃ n : ℕ, (parent root src rev f)^[n] w = root from
      this (dist root src rev hconn v) v rfl
    intro d
    induction d with
    | zero =>
      intro w hw
      exact ⟨0, (dist_eq_zero_iff root src rev hconn w).mp hw⟩
    | succ d ih =>
      intro w hw
      have hwne : w ≠ root := by
        intro h
        rw [h, dist_root] at hw
        omega
      have hspec := Classical.choose_spec (exists_pred_of_ne_root root src rev hrev hconn hwne)
      have hpar : parent root src rev f w = src (rev (Classical.choose (exists_pred_of_ne_root root src rev hrev hconn hwne))) := by
        simp [parent, f, hwne]
      have hdist : dist root src rev hconn (parent root src rev f w) = d := by
        rw [hpar]
        omega
      rcases ih (parent root src rev f w) hdist with ⟨n, hn⟩
      exact ⟨n + 1, by rw [Function.iterate_succ_apply, hn]⟩

private def lap (src : A → V) (rev : A → A) (f : V → ℤ) (v : V) : ℤ :=
  ∑ a : A, if src a = v then f v - f (src (rev a)) else 0

private lemma lap_add (src : A → V) (rev : A → A) (f g : V → ℤ) :
    lap src rev (f + g) = lap src rev f + lap src rev g := by
  ext v
  simp only [lap, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

private lemma lap_sub (src : A → V) (rev : A → A) (f g : V → ℤ) :
    lap src rev (f - g) = lap src rev f - lap src rev g := by
  ext v
  simp only [lap, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

private lemma lap_smul (src : A → V) (rev : A → A) (c : ℤ) (f : V → ℤ) :
    lap src rev (fun v => c * f v) = fun v => c * lap src rev f v := by
  ext v
  simp only [lap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

private lemma lap_const (src : A → V) (rev : A → A) (c : ℤ) :
    lap src rev (fun _ => c) = 0 := by
  ext v
  simp [lap]

private lemma sum_lap (src : A → V) (rev : Equiv.Perm A) (f : V → ℤ) :
    ∑ v : V, lap src rev f v = 0 := by
  simp only [lap]
  rw [Finset.sum_comm]
  have h1 : ∀ a : A, (∑ v : V, if src a = v then f v - f (src (rev a)) else 0) =
      f (src a) - f (src (rev a)) := by
    intro a
    rw [Finset.sum_ite_eq Finset.univ (src a)]
    simp
  simp_rw [h1, Finset.sum_sub_distrib]
  have h2 : (∑ a : A, f (src (rev a))) = ∑ a : A, f (src a) :=
    Equiv.sum_comp rev (fun a => f (src a))
  rw [h2, sub_self]

private lemma lap_eq_zero_const (root : V) (src : A → V) (rev : Equiv.Perm A)
    (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (adj src rev) root v)
    (f : V → ℤ) (hf : lap src rev f = 0) :
    ∀ v : V, f v = f root := by
  have hsum : ∑ a : A, (f (src a) - f (src (rev a))) ^ 2 = 0 := by
    have hA : ∑ a : A, f (src a) * (f (src a) - f (src (rev a))) = 0 := by
      have hrew : ∑ v : V, f v * lap src rev f v =
          ∑ a : A, f (src a) * (f (src a) - f (src (rev a))) := by
        simp only [lap, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        have : ∀ v : V, f v * (if src a = v then f v - f (src (rev a)) else 0) =
            if src a = v then f v * (f v - f (src (rev a))) else 0 := by
          intro v; split_ifs <;> ring
        simp_rw [this]
        rw [Finset.sum_ite_eq Finset.univ (src a)]
        simp
      rw [← hrew]
      simp [hf]
    have hB : ∑ a : A, f (src (rev a)) * (f (src a) - f (src (rev a))) = 0 := by
      have hcomp := Equiv.sum_comp rev (fun a => f (src (rev a)) * (f (src a) - f (src (rev a))))
      rw [← hcomp]
      have : ∀ a : A, f (src (rev (rev a))) * (f (src (rev a)) - f (src (rev (rev a)))) =
          -(f (src a) * (f (src a) - f (src (rev a)))) := by
        intro a; rw [hrev]; ring
      simp_rw [this, Finset.sum_neg_distrib, hA, neg_zero]
    have hsq : ∀ a : A, (f (src a) - f (src (rev a))) ^ 2 =
        f (src a) * (f (src a) - f (src (rev a))) -
        f (src (rev a)) * (f (src a) - f (src (rev a))) := by
      intro a; ring
    simp_rw [hsq, Finset.sum_sub_distrib, hA, hB, sub_self]
  have hedge : ∀ a : A, f (src a) = f (src (rev a)) := by
    intro a
    have hnonneg : ∀ b ∈ (Finset.univ : Finset A), 0 ≤ (f (src b) - f (src (rev b))) ^ 2 :=
      fun b _ => sq_nonneg _
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum a (Finset.mem_univ a)
    have : f (src a) - f (src (rev a)) = 0 := sq_eq_zero_iff.mp hzero
    linarith
  intro v
  have hreach := hconn v
  induction hreach with
  | refl => rfl
  | @tail b c _ hbc ih =>
    rcases hbc with ⟨a, rfl, rfl⟩
    rw [← hedge a, ih]

private lemma exists_superharmonic (root : V) (src : A → V) (rev : A → A)
    (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (adj src rev) root v) :
    ∃ h : V → ℕ, h root = 0 ∧ ∀ v, v ≠ root → 1 ≤ lap src rev (fun w => (h w : ℤ)) v := by
  classical
  let D : ℕ := (Finset.univ.image (dist root src rev hconn)).max'
    ⟨dist root src rev hconn root, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let M : ℕ := Fintype.card A + 1
  let F : ℕ → ℕ := fun k => ∑ i ∈ Finset.range k, M ^ (D - i)
  refine ⟨fun v => F (dist root src rev hconn v), ?_, ?_⟩
  · simp [F, dist_root]
  · intro v hv
    have hleD : ∀ w : V, dist root src rev hconn w ≤ D := fun w =>
      Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ w))
    rcases exists_pred_of_ne_root root src rev hrev hconn hv with ⟨a₀, ha₀src, ha₀dist⟩
    set d := dist root src rev hconn v
    have hd_pos : 1 ≤ d := by omega
    have hd_le : d ≤ D := hleD v
    have hF_succ : ∀ k, F (k + 1) = F k + M ^ (D - k) := fun k => Finset.sum_range_succ _ k
    have hF_mono : Monotone F := by
      intro x y hxy
      exact Finset.sum_le_sum_of_subset (Finset.range_mono hxy)
    have hterm_a0 : (F d : ℤ) - (F (dist root src rev hconn (src (rev a₀))) : ℤ) =
        ((M ^ (D - (d - 1)) : ℕ) : ℤ) := by
      have h1 : dist root src rev hconn (src (rev a₀)) = d - 1 := by omega
      have h2 : d = (d - 1) + 1 := by omega
      rw [h1]
      conv_lhs => rw [h2, hF_succ]
      push_cast
      ring
    have hterm_any : ∀ a : A, src a = v →
        -((M ^ (D - d) : ℕ) : ℤ) ≤ (F d : ℤ) - (F (dist root src rev hconn (src (rev a))) : ℤ) := by
      intro a ha
      have hdw : dist root src rev hconn (src (rev a)) ≤ d + 1 :=
        dist_le_succ_of_adj root src rev hconn ⟨a, ha, rfl⟩
      have hle : F (dist root src rev hconn (src (rev a))) ≤ F (d + 1) := hF_mono hdw
      rw [hF_succ] at hle
      omega
    let S := Finset.univ.filter (fun a : A => src a = v)
    have ha₀S : a₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀src⟩
    have hlap_eq : lap src rev (fun w => (F (dist root src rev hconn w) : ℤ)) v =
        ∑ a ∈ S, ((F d : ℤ) - (F (dist root src rev hconn (src (rev a))) : ℤ)) := by
      simp only [lap, S, Finset.sum_filter]
      rfl
    rw [hlap_eq, ← Finset.add_sum_erase _ _ ha₀S, hterm_a0]
    have hbound : ∑ a ∈ S.erase a₀, -((M ^ (D - d) : ℕ) : ℤ) ≤
        ∑ a ∈ S.erase a₀, ((F d : ℤ) - (F (dist root src rev hconn (src (rev a))) : ℤ)) := by
      refine Finset.sum_le_sum fun a ha => hterm_any a (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha)).2
    rw [Finset.sum_const, nsmul_eq_mul] at hbound
    have hcard : (S.erase a₀).card + 1 ≤ M := by
      have h1 : (S.erase a₀).card + 1 = S.card := Finset.card_erase_add_one ha₀S
      have h2 : S.card ≤ Fintype.card A := Finset.card_le_univ S
      omega
    have hpow : M ^ (D - (d - 1)) = M * M ^ (D - d) := by
      have : D - (d - 1) = (D - d) + 1 := by omega
      rw [this, pow_succ']
    have hpow_pos : 1 ≤ (M ^ (D - d) : ℕ) := Nat.one_le_pow _ _ (by omega)
    have hcast : ((M ^ (D - (d - 1)) : ℕ) : ℤ) = (M : ℤ) * ((M ^ (D - d) : ℕ) : ℤ) := by
      rw [hpow]; push_cast; ring
    have hstep1 : ((M ^ (D - d) : ℕ) : ℤ) ≤
        (M : ℤ) * ((M ^ (D - d) : ℕ) : ℤ) + ((S.erase a₀).card : ℤ) * -((M ^ (D - d) : ℕ) : ℤ) := by
      have hM : ((S.erase a₀).card : ℤ) + 1 ≤ (M : ℤ) := by exact_mod_cast hcard
      nlinarith
    have hpp : (1 : ℤ) ≤ ((M ^ (D - d) : ℕ) : ℤ) := by exact_mod_cast hpow_pos
    linarith

end GraphHelpers

section UnicycleAndRotor

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]

private def ValidRot (root : V) (src : A → V) (ρ : V → Option A) : Prop :=
  ρ root = none ∧ ∀ v, v ≠ root → ∃ a, ρ v = some a ∧ src a = v

private def parentV (root v : V) (src : A → V) (rev : A → A)
    (ρ : V → Option A) (w : V) : V :=
  if w = root then v else parent root src rev ρ w

private abbrev Unicycle (root v : V) (src : A → V) (rev : A → A) :=
  { p : V × (V → Option A) // ValidRot root src p.2 ∧
    ∀ w, ∃ k : ℕ, (parentV root v src rev p.2)^[k] w = p.1 }

private lemma parentV_eq_parent {root v : V} {src : A → V} {rev : A → A}
    {ρ : V → Option A} {w : V} (hw : w ≠ root) :
    parentV root v src rev ρ w = parent root src rev ρ w := by
  simp [parentV, hw]

private lemma root_mem_unicycle_iff (root v : V) (src : A → V) (rev : A → A)
    (ρ : V → Option A) :
    (∀ w, ∃ k : ℕ, (parentV root v src rev ρ)^[k] w = root) ↔
    (∀ w, ∃ k : ℕ, (parent root src rev ρ)^[k] w = root) := by
  constructor
  · intro h w
    classical
    let k := Nat.find (h w)
    have hk : (parentV root v src rev ρ)^[k] w = root := Nat.find_spec (h w)
    have hmin : ∀ i < k, (parentV root v src rev ρ)^[i] w ≠ root := fun i hi => Nat.find_min (h w) hi
    have heq : ∀ i ≤ k, (parent root src rev ρ)^[i] w = (parentV root v src rev ρ)^[i] w := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
        exact (parentV_eq_parent (hmin i (by omega))).symm
    exact ⟨k, (heq k le_rfl).trans hk⟩
  · intro h w
    classical
    let k := Nat.find (h w)
    have hk : (parent root src rev ρ)^[k] w = root := Nat.find_spec (h w)
    have hmin : ∀ i < k, (parent root src rev ρ)^[i] w ≠ root := fun i hi => Nat.find_min (h w) hi
    have heq : ∀ i ≤ k, (parentV root v src rev ρ)^[i] w = (parent root src rev ρ)^[i] w := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
        exact parentV_eq_parent (hmin i (by omega))
    exact ⟨k, (heq k le_rfl).trans hk⟩

private lemma reach_after_update {f g : V → V} {u : V}
    (hagree : ∀ x, x ≠ u → g x = f x)
    {w : V} (h : ∃ k : ℕ, f^[k] w = u) :
    ∃ m : ℕ, g^[m] w = u := by
  classical
  let k := Nat.find h
  have hk : f^[k] w = u := Nat.find_spec h
  have hmin : ∀ i < k, f^[i] w ≠ u := fun i hi => Nat.find_min h hi
  have heq : ∀ i ≤ k, g^[i] w = f^[i] w := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      exact hagree _ (hmin i (by omega))
  exact ⟨k, (heq k le_rfl).trans hk⟩

private def cycStep (root v : V) (src : A → V) (rev next : Equiv.Perm A)
    (hsrc : ∀ a, src (next a) = src a)
    (p : Unicycle root v src rev) : Unicycle root v src rev :=
  if hu : p.val.1 = root then
    ⟨(v, p.val.2), p.2.1, fun w => by
      rcases p.2.2 w with ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply', hk, hu]
      simp [parentV]⟩
  else
    ⟨step root src rev next p.val, by
      rcases p.2.1.2 p.val.1 hu with ⟨a, ha, hasrc⟩
      have hstep : step root src rev next p.val =
          (src (rev (next a)), Function.update p.val.2 p.val.1 (some (next a))) := by
        simp [step, hu, ha]
      rw [hstep]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp [Function.update, Ne.symm hu, p.2.1.1]
      · intro w hw
        by_cases hwu : w = p.val.1
        · subst hwu
          exact ⟨next a, by simp, by rw [hsrc, hasrc]⟩
        · simp only [Function.update_of_ne hwu]
          exact p.2.1.2 w hw
      · intro w
        have hagree : ∀ x, x ≠ p.val.1 →
            parentV root v src rev (Function.update p.val.2 p.val.1 (some (next a))) x =
            parentV root v src rev p.val.2 x := by
          intro x hx
          simp [parentV, parent, Function.update_of_ne hx]
        have hgu : parentV root v src rev (Function.update p.val.2 p.val.1 (some (next a))) p.val.1 =
            src (rev (next a)) := by
          simp [parentV, parent, hu]
        rcases reach_after_update hagree (p.2.2 w) with ⟨m, hm⟩
        exact ⟨m + 1, by rw [Function.iterate_succ_apply', hm, hgu]⟩⟩

private lemma cycStep_val_root (root v : V) (src : A → V) (rev next : Equiv.Perm A)
    (hsrc : ∀ a, src (next a) = src a)
    (p : Unicycle root v src rev) (hu : p.val.1 = root) :
    (cycStep root v src rev next hsrc p).val = (v, p.val.2) := by
  unfold cycStep
  rw [dif_pos hu]

private lemma cycStep_val_ne (root v : V) (src : A → V) (rev next : Equiv.Perm A)
    (hsrc : ∀ a, src (next a) = src a)
    (p : Unicycle root v src rev) (hu : p.val.1 ≠ root) :
    (cycStep root v src rev next hsrc p).val = step root src rev next p.val := by
  unfold cycStep
  rw [dif_neg hu]

private lemma unique_cycle_pred {f : V → V} {u' u₁ u₂ : V}
    (hf1 : f u₁ = u') (hr1 : ∃ k, f^[k] u' = u₁)
    (hf2 : f u₂ = u') (hr2 : ∃ k, f^[k] u' = u₂) : u₁ = u₂ := by
  classical
  let m := Nat.find hr1
  have hm : f^[m] u' = u₁ := Nat.find_spec hr1
  have hmin : ∀ i < m, f^[i] u' ≠ u₁ := fun i hi => Nat.find_min hr1 hi
  have hper : f^[m + 1] u' = u' := by
    rw [Function.iterate_succ_apply', hm, hf1]
  have hmod : ∀ k, f^[k] u' = f^[k % (m + 1)] u' := by
    intro k
    have hdiv : ∀ q, f^[q * (m + 1)] u' = u' := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.succ_mul, Function.iterate_add_apply, hper, ih]
    conv_lhs => rw [← Nat.div_add_mod k (m + 1), mul_comm, add_comm, Function.iterate_add_apply, hdiv]
  rcases hr2 with ⟨k, hk⟩
  set r := k % (m + 1)
  have hrlt : r < m + 1 := Nat.mod_lt k (Nat.succ_pos m)
  have hu2 : f^[r] u' = u₂ := by rw [← hmod k, hk]
  have hfr : f^[r + 1] u' = u' := by rw [Function.iterate_succ_apply', hu2, hf2]
  by_cases hrm : r = m
  · rw [← hu2, hrm, hm]
  · have hrltm : r < m := by omega
    have hcontra : f^[m - (r + 1)] u' = u₁ := by
      calc f^[m - (r + 1)] u' = f^[m - (r + 1)] (f^[r + 1] u') := by rw [hfr]
      _ = f^[m - (r + 1) + (r + 1)] u' := (Function.iterate_add_apply f _ _ u').symm
      _ = f^[m] u' := by rw [Nat.sub_add_cancel (by omega)]
      _ = u₁ := hm
    exact (hmin (m - (r + 1)) (by omega) hcontra).elim

private lemma cycStep_pred_spec (root v : V) (src : A → V) (rev next : Equiv.Perm A)
    (hsrc : ∀ a, src (next a) = src a)
    (p : Unicycle root v src rev) :
    parentV root v src rev (cycStep root v src rev next hsrc p).val.2 p.val.1 =
      (cycStep root v src rev next hsrc p).val.1 ∧
    ∃ k, (parentV root v src rev (cycStep root v src rev next hsrc p).val.2)^[k]
      (cycStep root v src rev next hsrc p).val.1 = p.val.1 := by
  by_cases hu : p.val.1 = root
  · rw [cycStep_val_root root v src rev next hsrc p hu]
    refine ⟨?_, p.2.2 v⟩
    simp [parentV, hu]
  · rw [cycStep_val_ne root v src rev next hsrc p hu]
    rcases p.2.1.2 p.val.1 hu with ⟨a, ha, _⟩
    have hstep : step root src rev next p.val =
        (src (rev (next a)), Function.update p.val.2 p.val.1 (some (next a))) := by
      simp [step, hu, ha]
    rw [hstep]
    have hagree : ∀ x, x ≠ p.val.1 →
        parentV root v src rev (Function.update p.val.2 p.val.1 (some (next a))) x =
        parentV root v src rev p.val.2 x := by
      intro x hx
      simp [parentV, parent, Function.update_of_ne hx]
    have hgu : parentV root v src rev (Function.update p.val.2 p.val.1 (some (next a))) p.val.1 =
        src (rev (next a)) := by
      simp [parentV, parent, hu]
    exact ⟨hgu, reach_after_update hagree (p.2.2 (src (rev (next a))))⟩

private lemma cycStep_injective (root v : V) (src : A → V) (rev next : Equiv.Perm A)
    (hsrc : ∀ a, src (next a) = src a) :
    Function.Injective (cycStep root v src rev next hsrc) := by
  intro p₁ p₂ h
  have h1 := cycStep_pred_spec root v src rev next hsrc p₁
  have h2 := cycStep_pred_spec root v src rev next hsrc p₂
  rw [h] at h1
  have hu : p₁.val.1 = p₂.val.1 := unique_cycle_pred h1.1 h1.2 h2.1 h2.2
  apply Subtype.ext
  apply Prod.ext hu
  by_cases hroot : p₁.val.1 = root
  · have hroot2 : p₂.val.1 = root := hu.symm.trans hroot
    have hval : (cycStep root v src rev next hsrc p₁).val = (cycStep root v src rev next hsrc p₂).val :=
      congrArg Subtype.val h
    rw [cycStep_val_root root v src rev next hsrc p₁ hroot,
      cycStep_val_root root v src rev next hsrc p₂ hroot2] at hval
    exact (Prod.ext_iff.mp hval).2
  · have hroot2 : p₂.val.1 ≠ root := fun hr => hroot (hu.trans hr)
    rcases p₁.2.1.2 p₁.val.1 hroot with ⟨a₁, ha₁, _⟩
    rcases p₂.2.1.2 p₂.val.1 hroot2 with ⟨a₂, ha₂, _⟩
    have hval0 : (cycStep root v src rev next hsrc p₁).val = (cycStep root v src rev next hsrc p₂).val :=
      congrArg Subtype.val h
    rw [cycStep_val_ne root v src rev next hsrc p₁ hroot,
      cycStep_val_ne root v src rev next hsrc p₂ hroot2] at hval0
    have hs1 : step root src rev next p₁.val =
        (src (rev (next a₁)), Function.update p₁.val.2 p₁.val.1 (some (next a₁))) := by
      simp [step, hroot, ha₁]
    have hs2 : step root src rev next p₂.val =
        (src (rev (next a₂)), Function.update p₂.val.2 p₂.val.1 (some (next a₂))) := by
      simp [step, hroot2, ha₂]
    rw [hs1, hs2] at hval0
    have hval : Function.update p₁.val.2 p₁.val.1 (some (next a₁)) =
        Function.update p₂.val.2 p₂.val.1 (some (next a₂)) := (Prod.ext_iff.mp hval0).2
    funext w
    by_cases hw : w = p₂.val.1
    · have hupd := congrFun hval p₂.val.1
      rw [← hu, Function.update_self, Function.update_self] at hupd
      have ha : a₁ = a₂ := next.injective (Option.some.inj hupd)
      rw [hw, ← hu, ha₁, ha, hu, ha₂]
    · have hupd := congrFun hval w
      rw [Function.update_of_ne (by rw [hu]; exact hw), Function.update_of_ne hw] at hupd
      exact hupd

private lemma firstReturn_exists {X : Type*} [Finite X] (f : X → X)
    (hf : Function.Injective f) (S : Set X) (x : S) :
    ∃ n : ℕ, 0 < n ∧ f^[n] x.val ∈ S := by
  have hper : ∃ n : ℕ, 0 < n ∧ f^[n] x.val = x.val := by
    have hfin := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n] x.val)
    rcases hfin with ⟨i, j, hne, hij0⟩
    have hij : f^[i] x.val = f^[j] x.val := hij0
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · refine ⟨j - i, by omega, ?_⟩
      have hcomp : f^[i] (f^[j - i] x.val) = f^[i] x.val := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt), hij.symm]
      exact (hf.iterate i) hcomp
    · refine ⟨i - j, by omega, ?_⟩
      have hcomp : f^[j] (f^[i - j] x.val) = f^[j] x.val := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt), hij]
      exact (hf.iterate j) hcomp
  rcases hper with ⟨n, hn, hfn⟩
  exact ⟨n, hn, hfn.symm ▸ x.2⟩

private noncomputable def firstReturn {X : Type*} [Finite X] (f : X → X)
    (hf : Function.Injective f) (S : Set X) (x : S) : ℕ := by
  classical
  exact Nat.find (firstReturn_exists f hf S x)

private lemma firstReturn_spec {X : Type*} [Finite X] (f : X → X)
    (hf : Function.Injective f) (S : Set X) (x : S) :
    0 < firstReturn f hf S x ∧
    f^[firstReturn f hf S x] x.val ∈ S ∧
    ∀ m, 0 < m → m < firstReturn f hf S x → f^[m] x.val ∉ S := by
  classical
  unfold firstReturn
  have hspec := Nat.find_spec (firstReturn_exists f hf S x)
  refine ⟨hspec.1, hspec.2, fun m hm1 hm2 => ?_⟩
  intro hmem
  exact Nat.find_min (firstReturn_exists f hf S x) hm2 ⟨hm1, hmem⟩

private noncomputable def firstReturnMap {X : Type*} [Finite X] (f : X → X)
    (hf : Function.Injective f) (S : Set X) : Equiv.Perm S :=
  Equiv.ofBijective (fun x => ⟨f^[firstReturn f hf S x] x.val, (firstReturn_spec f hf S x).2.1⟩)
    (Finite.injective_iff_bijective.mp (by
      intro x y hxy
      have hval : f^[firstReturn f hf S x] x.val = f^[firstReturn f hf S y] y.val :=
        congrArg Subtype.val hxy
      set kx := firstReturn f hf S x
      set ky := firstReturn f hf S y
      have hkx := firstReturn_spec f hf S x
      have hky := firstReturn_spec f hf S y
      by_cases hlt : kx < ky
      · have hcomp : f^[kx] x.val = f^[kx] (f^[ky - kx] y.val) := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt), hval]
        have heq : x.val = f^[ky - kx] y.val := (hf.iterate kx) hcomp
        exact (hky.2.2 (ky - kx) (by omega) (by omega) (heq ▸ x.2)).elim
      · by_cases hgt : ky < kx
        · have hcomp : f^[ky] (f^[kx - ky] x.val) = f^[ky] y.val := by
            rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hgt), hval]
          have heq : f^[kx - ky] x.val = y.val := (hf.iterate ky) hcomp
          exact (hkx.2.2 (kx - ky) (by omega) (by omega) (heq.symm ▸ y.2)).elim
        · have heqk : kx = ky := by omega
          rw [heqk] at hval
          exact Subtype.ext ((hf.iterate ky) hval)))

private def treeToRootUnicycle (root v : V) (src : A → V) (rev : A → A) :
    Trees root src rev ≃ { p : Unicycle root v src rev // p.val.1 = root } where
  toFun t := ⟨⟨(root, t.val), ⟨⟨t.2.1, t.2.2.1⟩,
    (root_mem_unicycle_iff root v src rev t.val).mpr t.2.2.2⟩⟩, rfl⟩
  invFun p := ⟨p.val.val.2, p.val.2.1.1, p.val.2.1.2,
    (root_mem_unicycle_iff root v src rev p.val.val.2).mp
      (fun w => (p.val.2.2 w).imp fun _ hk => hk.trans p.2)⟩
  left_inv t := Subtype.ext rfl
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · exact p.2.symm
    · rfl

private noncomputable def rotor (root : V) (src : A → V) (rev next : Equiv.Perm A)
    (hsrc : ∀ a, src (next a) = src a) (v : V) :
    Equiv.Perm (Trees root src rev) :=
  (treeToRootUnicycle root v src rev).trans
    ((firstReturnMap (cycStep root v src rev next hsrc)
      (cycStep_injective root v src rev next hsrc)
      { p : Unicycle root v src rev | p.val.1 = root }).trans
      (treeToRootUnicycle root v src rev).symm)

private lemma rotor_root (root : V) (src : A → V) (rev next : Equiv.Perm A)
    (hsrc : ∀ a, src (next a) = src a) :
    rotor root src rev next hsrc root = 1 := by
  ext t
  unfold rotor firstReturnMap
  simp only [Equiv.trans_apply, Equiv.ofBijective_apply, Equiv.Perm.one_apply]
  set x := treeToRootUnicycle root root src rev t
  have hspec := firstReturn_spec (cycStep root root src rev next hsrc)
    (cycStep_injective root root src rev next hsrc)
    { p : Unicycle root root src rev | p.val.1 = root } x
  have h1 : (cycStep root root src rev next hsrc)^[1] x.val = x.val := by
    apply Subtype.ext
    change (cycStep root root src rev next hsrc x.val).val = x.val.val
    rw [cycStep_val_root root root src rev next hsrc x.val x.2]
    exact Prod.ext x.2.symm rfl
  have hk1 : firstReturn (cycStep root root src rev next hsrc)
      (cycStep_injective root root src rev next hsrc)
      { p : Unicycle root root src rev | p.val.1 = root } x = 1 := by
    by_contra hne
    have hgt : 1 < firstReturn (cycStep root root src rev next hsrc)
        (cycStep_injective root root src rev next hsrc)
        { p : Unicycle root root src rev | p.val.1 = root } x := by
      have := hspec.1; omega
    exact hspec.2.2 1 Nat.zero_lt_one hgt (h1.symm ▸ x.2)
  apply Subtype.ext
  have hfr : (cycStep root root src rev next hsrc)^[firstReturn (cycStep root root src rev next hsrc)
      (cycStep_injective root root src rev next hsrc)
      { p : Unicycle root root src rev | p.val.1 = root } x] x.val = x.val := by
    rw [hk1]; exact h1
  have hfr2 := congrArg (fun q : Unicycle root root src rev => q.val.2) hfr
  exact hfr2

private lemma rotor_spec (root : V) (src : A → V) (rev next : Equiv.Perm A)
    (hsrc : ∀ a, src (next a) = src a) (v : V) (t : Trees root src rev) :
    ∃ n : ℕ, (step root src rev next)^[n] (v, t.val) =
      (root, (rotor root src rev next hsrc v t).val) ∧
      ∀ i < n, ((step root src rev next)^[i] (v, t.val)).1 ≠ root := by
  set f := cycStep root v src rev next hsrc
  set x := treeToRootUnicycle root v src rev t
  set k := firstReturn f (cycStep_injective root v src rev next hsrc)
    { p : Unicycle root v src rev | p.val.1 = root } x
  have hspec := firstReturn_spec f (cycStep_injective root v src rev next hsrc)
    { p : Unicycle root v src rev | p.val.1 = root } x
  have h1 : (f x.val).val = (v, t.val) :=
    cycStep_val_root root v src rev next hsrc x.val x.2
  have hiter : ∀ j ≤ k - 1, (f^[j + 1] x.val).val = (step root src rev next)^[j] (v, t.val) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [h1]
    | succ j ih =>
      intro hj
      have hne : (f^[j + 1] x.val).val.1 ≠ root := hspec.2.2 (j + 1) (Nat.succ_pos j) (by omega)
      have hstep_eq : (f (f^[j + 1] x.val)).val = step root src rev next (f^[j + 1] x.val).val :=
        cycStep_val_ne root v src rev next hsrc _ hne
      have e1 : f^[j + 1 + 1] x.val = f (f^[j + 1] x.val) := Function.iterate_succ_apply' f (j + 1) x.val
      rw [e1, hstep_eq]
      exact (congrArg (step root src rev next) (ih (by omega))).trans
        (Function.iterate_succ_apply' (step root src rev next) j (v, t.val)).symm
  refine ⟨k - 1, ?_, ?_⟩
  · have hk_eq := hiter (k - 1) le_rfl
    rw [Nat.sub_add_cancel hspec.1] at hk_eq
    rw [← hk_eq]
    have hroot : (f^[k] x.val).val.1 = root := hspec.2.1
    apply Prod.ext hroot
    rfl
  · intro i hi
    rw [← hiter i (by omega)]
    exact hspec.2.2 (i + 1) (Nat.succ_pos i) (by omega)

end UnicycleAndRotor

section MultiChip

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]

private structure FireState (V A : Type*) where
  chips : V → ℕ
  rot : V → Option A
  odo : V → ℕ

private def fireAt (src : A → V) (rev next : A → A) (v : V) (a : A)
    (s : FireState V A) : FireState V A :=
  let c1 := Function.update s.chips v (s.chips v - 1)
  let w := src (rev (next a))
  { chips := Function.update c1 w (c1 w + 1)
    rot := Function.update s.rot v (some (next a))
    odo := Function.update s.odo v (s.odo v + 1) }

private inductive FireStep (root : V) (src : A → V) (rev next : A → A) :
    FireState V A → FireState V A → Prop
  | fire (s : FireState V A) (v : V) (a : A)
      (hv : v ≠ root) (hc : 0 < s.chips v) (ha : s.rot v = some a) :
      FireStep root src rev next s (fireAt src rev next v a s)

private def NormalForm (root : V) (s : FireState V A) : Prop :=
  ∀ v, v ≠ root → s.chips v = 0

private lemma fireAt_chips_int (src : A → V) (rev next : A → A) (v : V) (a : A)
    (s : FireState V A) (hc : 0 < s.chips v) (x : V) :
    ((fireAt src rev next v a s).chips x : ℤ) =
      (s.chips x : ℤ) - (if x = v then 1 else 0) + (if x = src (rev (next a)) then 1 else 0) := by
  unfold fireAt
  dsimp only
  by_cases hxw : x = src (rev (next a))
  · subst hxw
    rw [Function.update_self]
    by_cases hxv : src (rev (next a)) = v
    · rw [hxv, Function.update_self]
      simp only [↓reduceIte]
      omega
    · rw [Function.update_of_ne hxv]
      simp only [hxv, ↓reduceIte]
      omega
  · rw [Function.update_of_ne hxw]
    by_cases hxv : x = v
    · subst hxv
      rw [Function.update_self]
      simp only [hxw, ↓reduceIte]
      omega
    · rw [Function.update_of_ne hxv]
      simp only [hxv, hxw, ↓reduceIte]
      omega

private lemma fireStep_diamond (root : V) (src : A → V) (rev next : A → A)
    {s s₁ s₂ : FireState V A}
    (h1 : FireStep root src rev next s s₁) (h2 : FireStep root src rev next s s₂) :
    s₁ = s₂ ∨ ∃ s₃, FireStep root src rev next s₁ s₃ ∧ FireStep root src rev next s₂ s₃ := by
  cases h1 with
  | fire v₁ a₁ hv₁ hc₁ ha₁ =>
    cases h2 with
    | fire v₂ a₂ hv₂ hc₂ ha₂ =>
      by_cases hveq : v₁ = v₂
      · subst hveq
        have ha : a₁ = a₂ := Option.some.inj (ha₁.symm.trans ha₂)
        subst ha
        left; rfl
      · right
        have hc₂' : 0 < (fireAt src rev next v₁ a₁ s).chips v₂ := by
          have := fireAt_chips_int src rev next v₁ a₁ s hc₁ v₂
          have hne : v₂ ≠ v₁ := Ne.symm hveq
          simp only [hne, ↓reduceIte] at this
          omega
        have hc₁' : 0 < (fireAt src rev next v₂ a₂ s).chips v₁ := by
          have := fireAt_chips_int src rev next v₂ a₂ s hc₂ v₁
          simp only [hveq, ↓reduceIte] at this
          omega
        have ha₂' : (fireAt src rev next v₁ a₁ s).rot v₂ = some a₂ := by
          simp [fireAt, Function.update_of_ne (Ne.symm hveq), ha₂]
        have ha₁' : (fireAt src rev next v₂ a₂ s).rot v₁ = some a₁ := by
          simp [fireAt, Function.update_of_ne hveq, ha₁]
        have hcomm : fireAt src rev next v₂ a₂ (fireAt src rev next v₁ a₁ s) =
            fireAt src rev next v₁ a₁ (fireAt src rev next v₂ a₂ s) := by
          have hchips : (fireAt src rev next v₂ a₂ (fireAt src rev next v₁ a₁ s)).chips =
              (fireAt src rev next v₁ a₁ (fireAt src rev next v₂ a₂ s)).chips := by
            ext x
            have hL := fireAt_chips_int src rev next v₂ a₂ (fireAt src rev next v₁ a₁ s) hc₂' x
            have hL1 := fireAt_chips_int src rev next v₁ a₁ s hc₁ x
            have hR := fireAt_chips_int src rev next v₁ a₁ (fireAt src rev next v₂ a₂ s) hc₁' x
            have hR1 := fireAt_chips_int src rev next v₂ a₂ s hc₂ x
            omega
          have hrot : (fireAt src rev next v₂ a₂ (fireAt src rev next v₁ a₁ s)).rot =
              (fireAt src rev next v₁ a₁ (fireAt src rev next v₂ a₂ s)).rot := by
            simp only [fireAt]
            exact Function.update_comm hveq _ _ _
          have hodo : (fireAt src rev next v₂ a₂ (fireAt src rev next v₁ a₁ s)).odo =
              (fireAt src rev next v₁ a₁ (fireAt src rev next v₂ a₂ s)).odo := by
            ext x
            by_cases hx1 : x = v₁
            · rw [hx1]; simp [fireAt, hveq]
            · by_cases hx2 : x = v₂
              · rw [hx2]; simp [fireAt, Ne.symm hveq]
              · simp [fireAt, hx1, hx2]
          rcases h1 : fireAt src rev next v₂ a₂ (fireAt src rev next v₁ a₁ s) with ⟨c1, r1, o1⟩
          rcases h2 : fireAt src rev next v₁ a₁ (fireAt src rev next v₂ a₂ s) with ⟨c2, r2, o2⟩
          rw [h1, h2] at hchips hrot hodo
          simp only at hchips hrot hodo
          rw [hchips, hrot, hodo]
        refine ⟨fireAt src rev next v₂ a₂ (fireAt src rev next v₁ a₁ s),
          FireStep.fire _ v₂ a₂ hv₂ hc₂' ha₂', ?_⟩
        rw [hcomm]
        exact FireStep.fire _ v₁ a₁ hv₁ hc₁' ha₁'

private inductive FireSteps (root : V) (src : A → V) (rev next : A → A) :
    ℕ → FireState V A → FireState V A → Prop
  | refl (s : FireState V A) : FireSteps root src rev next 0 s s
  | step {n : ℕ} {s₁ s₂ s₃ : FireState V A} :
      FireStep root src rev next s₁ s₂ →
      FireSteps root src rev next n s₂ s₃ →
      FireSteps root src rev next (n + 1) s₁ s₃

private lemma fireSteps_trans {root : V} {src : A → V} {rev next : A → A}
    {m n : ℕ} {s₁ s₂ s₃ : FireState V A}
    (h1 : FireSteps root src rev next m s₁ s₂)
    (h2 : FireSteps root src rev next n s₂ s₃) :
    FireSteps root src rev next (m + n) s₁ s₃ := by
  induction h1 with
  | refl _ => simpa using h2
  | step hs _ ih =>
    rw [Nat.succ_add]
    exact FireSteps.step hs (ih h2)

private lemma fireSteps_normal_step {root : V} {src : A → V} {rev next : A → A}
    {n : ℕ} {s t y : FireState V A}
    (hst : FireSteps root src rev next n s t) (ht : NormalForm root t)
    (hsy : FireStep root src rev next s y) :
    ∃ k, k + 1 = n ∧ FireSteps root src rev next k y t := by
  induction hst generalizing y with
  | refl _ =>
    cases hsy with
    | fire v _ hv hc _ =>
      exact (Nat.ne_of_gt hc (ht v hv)).elim
  | @step m s₁ s₂ s₃ hs₁₂ hs₂₃ ih =>
    rcases fireStep_diamond root src rev next hs₁₂ hsy with rfl | ⟨w, hw1, hw2⟩
    · exact ⟨m, rfl, hs₂₃⟩
    · rcases ih ht hw1 with ⟨k, hk, hwt⟩
      exact ⟨k + 1, by omega, FireSteps.step hw2 hwt⟩

private lemma fireSteps_unique_normal {root : V} {src : A → V} {rev next : A → A}
    {m n : ℕ} {s t₁ t₂ : FireState V A}
    (h1 : FireSteps root src rev next m s t₁) (ht1 : NormalForm root t₁)
    (h2 : FireSteps root src rev next n s t₂) (ht2 : NormalForm root t₂) :
    t₁ = t₂ := by
  induction h2 generalizing m with
  | refl _ =>
    cases h1 with
    | refl _ => rfl
    | step hs _ =>
      cases hs with
      | fire v _ hv hc _ =>
        exact (Nat.ne_of_gt hc (ht2 v hv)).elim
  | @step k s₁ s₂ s₃ hs₁₂ hs₂₃ ih =>
    rcases fireSteps_normal_step h1 ht1 hs₁₂ with ⟨m', _, hm'⟩
    exact ih hm' ht2

private def addChip (c : V → ℕ) (v : V) : V → ℕ :=
  Function.update c v (c v + 1)

private lemma fireSteps_of_step_iter (root : V) (src : A → V) (rev next : Equiv.Perm A)
    (hsrc : ∀ a, src (next a) = src a)
    (c : V → ℕ) (o : V → ℕ) (v : V) (t : Trees root src rev) :
    ∃ n o', FireSteps root src rev next n
      ⟨addChip c v, t.val, o⟩
      ⟨addChip c root, (rotor root src rev next hsrc v t).val, o'⟩ := by
  rcases rotor_spec root src rev next hsrc v t with ⟨n, hn, hne⟩
  suffices ∀ k ≤ n, ∀ (p : V × (V → Option A)),
      ValidRot root src p.2 →
      (∀ i < k, ((step root src rev next)^[i] p).1 ≠ root) →
      ∃ o', FireSteps root src rev next k
        ⟨addChip c p.1, p.2, o⟩
        ⟨addChip c ((step root src rev next)^[k] p).1, ((step root src rev next)^[k] p).2, o'⟩ by
    rcases this n le_rfl (v, t.val) ⟨t.2.1, t.2.2.1⟩ hne with ⟨o', ho'⟩
    rw [hn] at ho'
    exact ⟨n, o', ho'⟩
  intro k
  induction k generalizing o with
  | zero =>
    intro _ p _ _
    exact ⟨o, FireSteps.refl _⟩
  | succ k ih =>
    intro hk p hval hne_k
    have hpne : p.1 ≠ root := hne_k 0 (Nat.succ_pos k)
    rcases hval.2 p.1 hpne with ⟨a, ha, hasrc⟩
    have hstep_p : step root src rev next p =
        (src (rev (next a)), Function.update p.2 p.1 (some (next a))) := by
      simp [step, hpne, ha]
    have hval' : ValidRot root src (step root src rev next p).2 := by
      rw [hstep_p]
      refine ⟨by simp [Function.update, Ne.symm hpne, hval.1], fun w hw => ?_⟩
      by_cases hwp : w = p.1
      · subst hwp; exact ⟨next a, by simp, by rw [hsrc, hasrc]⟩
      · simp only [Function.update_of_ne hwp]; exact hval.2 w hw
    have hfire : FireStep root src rev next
        ⟨addChip c p.1, p.2, o⟩
        ⟨addChip c (step root src rev next p).1, (step root src rev next p).2,
          Function.update o p.1 (o p.1 + 1)⟩ := by
      have hcpos : 0 < addChip c p.1 p.1 := by simp [addChip]
      have hfs : FireStep root src rev next ⟨addChip c p.1, p.2, o⟩
          (fireAt src rev next p.1 a ⟨addChip c p.1, p.2, o⟩) :=
        FireStep.fire ⟨addChip c p.1, p.2, o⟩ p.1 a hpne hcpos ha
      convert hfs using 1
      rw [hstep_p]
      simp only [fireAt, addChip]
      congr 1
      ext x
      by_cases hx1 : x = src (rev (next a))
      · subst hx1
        rw [Function.update_self, Function.update_self]
        by_cases hx2 : src (rev (next a)) = p.1
        · rw [hx2, Function.update_self, Function.update_self]; omega
        · rw [Function.update_of_ne hx2, Function.update_of_ne hx2]
      · rw [Function.update_of_ne hx1, Function.update_of_ne hx1]
        by_cases hx2 : x = p.1
        · subst hx2; rw [Function.update_self, Function.update_self]; omega
        · rw [Function.update_of_ne hx2, Function.update_of_ne hx2]
    have hne_next : ∀ i < k, ((step root src rev next)^[i] (step root src rev next p)).1 ≠ root := by
      intro i hi
      rw [← Function.iterate_succ_apply]
      exact hne_k (i + 1) (by omega)
    rcases ih (Function.update o p.1 (o p.1 + 1)) (by omega) (step root src rev next p) hval' hne_next with ⟨o', ho'⟩
    rw [← Function.iterate_succ_apply] at ho'
    exact ⟨o', FireSteps.step hfire ho'⟩

private lemma rotor_comm (root : V) (src : A → V) (rev next : Equiv.Perm A)
    (hsrc : ∀ a, src (next a) = src a) (u v : V) :
    Commute (rotor root src rev next hsrc u) (rotor root src rev next hsrc v) := by
  ext t
  apply Subtype.ext
  change (rotor root src rev next hsrc u (rotor root src rev next hsrc v t)).val =
    (rotor root src rev next hsrc v (rotor root src rev next hsrc u t)).val
  let c0 : V → ℕ := fun _ => 0
  have hadd_comm : ∀ (c : V → ℕ) (x y : V), addChip (addChip c x) y = addChip (addChip c y) x := by
    intro c x y
    ext z
    by_cases h1 : z = x
    · rw [h1]
      by_cases h2 : x = y
      · rw [h2]
      · simp [addChip, h2]
    · by_cases h2 : z = y
      · have hyx : y ≠ x := by rw [← h2]; exact h1
        rw [h2]; simp [addChip, hyx]
      · simp [addChip, h1, h2]
  rcases fireSteps_of_step_iter root src rev next hsrc (addChip c0 v) (fun _ => 0) u t with ⟨n1, o1, h1⟩
  rcases fireSteps_of_step_iter root src rev next hsrc (addChip c0 root) o1 v (rotor root src rev next hsrc u t) with ⟨n2, o2, h2⟩
  rw [hadd_comm c0 v root] at h1
  have hseq1 := fireSteps_trans h1 h2
  rcases fireSteps_of_step_iter root src rev next hsrc (addChip c0 u) (fun _ => 0) v t with ⟨m1, p1, g1⟩
  rcases fireSteps_of_step_iter root src rev next hsrc (addChip c0 root) p1 u (rotor root src rev next hsrc v t) with ⟨m2, p2, g2⟩
  rw [hadd_comm c0 u root] at g1
  have hseq2 := fireSteps_trans g1 g2
  rw [hadd_comm c0 u v] at hseq2
  have hnf1 : NormalForm root ⟨addChip (addChip c0 root) root, (rotor root src rev next hsrc v (rotor root src rev next hsrc u t)).val, o2⟩ := by
    intro w hw; simp [addChip, c0, hw]
  have hnf2 : NormalForm root ⟨addChip (addChip c0 root) root, (rotor root src rev next hsrc u (rotor root src rev next hsrc v t)).val, p2⟩ := by
    intro w hw; simp [addChip, c0, hw]
  have heq := fireSteps_unique_normal hseq1 hnf1 hseq2 hnf2
  exact (congrArg FireState.rot heq).symm

private def deg (src : A → V) (v : V) : ℕ :=
  (Finset.univ.filter (fun a : A => src a = v)).card

private lemma src_iterate_next (src : A → V) (next : Equiv.Perm A)
    (hsrc : ∀ a, src (next a) = src a) (a : A) (n : ℕ) :
    src (next^[n] a) = src a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', hsrc, ih]

private lemma next_cycle_period (src : A → V) (next : Equiv.Perm A)
    (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b) (a : A) :
    next^[deg src (src a)] a = a ∧
    ∀ i j, i < deg src (src a) → j < deg src (src a) → next^[i] a = next^[j] a → i = j := by
  classical
  have hper_ex : ∃ m : ℕ, 0 < m ∧ next^[m] a = a := by
    have hfin := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => next^[n] a)
    rcases hfin with ⟨i, j, hne, hij⟩
    wlog hlt : i < j generalizing i j
    · exact this j i hne.symm hij.symm (by omega)
    refine ⟨j - i, by omega, ?_⟩
    have hcomp : next^[i] (next^[j - i] a) = next^[i] a := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt), hij.symm]
    exact (next.injective.iterate i) hcomp
  let m := Nat.find hper_ex
  have hm : 0 < m ∧ next^[m] a = a := Nat.find_spec hper_ex
  have hmin : ∀ k, 0 < k → k < m → next^[k] a ≠ a := fun k hk1 hk2 => by
    intro h; exact Nat.find_min hper_ex hk2 ⟨hk1, h⟩
  have hinj : Set.InjOn (fun i => next^[i] a) (Finset.range m) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    dsimp only at hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hcomp : next^[i] (next^[j - i] a) = next^[i] a := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt), hij.symm]
      have heq := (next.injective.iterate i) hcomp
      exact hmin (j - i) (by omega) (by omega) heq
    · have hcomp : next^[j] (next^[i - j] a) = next^[j] a := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt), hij]
      have heq := (next.injective.iterate j) hcomp
      exact hmin (i - j) (by omega) (by omega) heq
  have himg : (Finset.range m).image (fun i => next^[i] a) =
      Finset.univ.filter (fun b : A => src b = src a) := by
    ext b
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact src_iterate_next src next hsrc a i
    · intro hb
      rcases hcyc a b hb.symm with ⟨n, hn⟩
      refine ⟨n % m, Nat.mod_lt n hm.1, ?_⟩
      have hdiv : ∀ q, next^[q * m] a = a := by
        intro q
        induction q with
        | zero => simp
        | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hm.2, ih]
      rw [← hn]
      conv_rhs => rw [← Nat.div_add_mod n m, mul_comm, add_comm, Function.iterate_add_apply, hdiv]
  have hmeq : m = deg src (src a) := by
    unfold deg
    rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_range]
  rw [← hmeq]
  exact ⟨hm.2, fun i j hi hj hij => hinj (Finset.mem_range.mpr hi) (Finset.mem_range.mpr hj) hij⟩

private lemma next_dvd_of_eq (src : A → V) (next : Equiv.Perm A)
    (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b)
    (a : A) (k : ℕ) (hk : next^[k] a = a) :
    deg src (src a) ∣ k := by
  have hper := next_cycle_period src next hsrc hcyc a
  set d := deg src (src a)
  have hdpos : 0 < d := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hdiv : ∀ q, next^[q * d] a = a := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hper.1, ih]
  have hmod : next^[k % d] a = a := by
    calc next^[k % d] a = next^[k % d] (next^[k / d * d] a) := by rw [hdiv]
    _ = next^[k % d + k / d * d] a := (Function.iterate_add_apply _ _ _ _).symm
    _ = next^[k] a := by rw [add_comm, mul_comm, Nat.div_add_mod]
    _ = a := hk
  have hr0 : k % d = 0 := hper.2 (k % d) 0 (Nat.mod_lt k hdpos) hdpos hmod
  exact Nat.dvd_of_mod_eq_zero hr0

private lemma next_iterate_mul_deg (src : A → V) (next : Equiv.Perm A)
    (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b)
    (a : A) (q : ℕ) :
    next^[q * deg src (src a)] a = a := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Function.iterate_add_apply, (next_cycle_period src next hsrc hcyc a).1, ih]

private lemma filter_range_add_mul_deg (src : A → V) (next : Equiv.Perm A)
    (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b)
    (a b : A) (hab : src b = src a) (k₀ q : ℕ) :
    ((Finset.range (k₀ + q * deg src (src a))).filter (fun i => next^[i + 1] a = b)).card =
    ((Finset.range k₀).filter (fun i => next^[i + 1] a = b)).card + q := by
  set d := deg src (src a)
  induction q with
  | zero => simp only [zero_mul, add_zero]
  | succ q ih =>
    have hqd : (q + 1) * d = q * d + d := by ring
    have hsplit : Finset.range (k₀ + (q + 1) * d) =
        Finset.range (k₀ + q * d) ∪
        (Finset.range d).map ⟨fun j => (k₀ + q * d) + j, add_right_injective _⟩ := by
      ext i
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro hi
        by_cases hlt : i < k₀ + q * d
        · left; exact hlt
        · right; exact ⟨i - (k₀ + q * d), by omega, by omega⟩
      · rintro (h | ⟨j, hj, rfl⟩) <;> omega
    have hdisj : Disjoint (Finset.range (k₀ + q * d))
        ((Finset.range d).map ⟨fun j => (k₀ + q * d) + j, add_right_injective _⟩) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_range, Finset.mem_map, Function.Embedding.coeFn_mk] at hi1 hi2
      rcases hi2 with ⟨j, _, rfl⟩
      omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter hdisj), ih]
    suffices (((Finset.range d).map ⟨fun j => (k₀ + q * d) + j, add_right_injective _⟩).filter
        (fun i => next^[i + 1] a = b)).card = 1 by
      omega
    set a' := next^[k₀ + q * d + 1] a
    have ha'_src : src a' = src a := src_iterate_next src next hsrc a _
    have hper := next_cycle_period src next hsrc hcyc a'
    rw [ha'_src] at hper
    have hdpos : 0 < d := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    rcases hcyc a' b (ha'_src.trans hab.symm) with ⟨n, hn⟩
    set r := n % d
    have hrlt : r < d := Nat.mod_lt n hdpos
    have hnr : next^[r] a' = b := by
      rw [← hn]
      have hdiv : next^[n / d * d] a' = a' := by
        simpa [ha'_src] using next_iterate_mul_deg src next hsrc hcyc a' (n / d)
      conv_rhs => rw [← Nat.div_add_mod n d, mul_comm, add_comm, Function.iterate_add_apply, hdiv]
    have hsingle : (((Finset.range d).map ⟨fun j => (k₀ + q * d) + j, add_right_injective _⟩).filter
        (fun i => next^[i + 1] a = b)) = {(k₀ + q * d) + r} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨j, hj, rfl⟩, hnext⟩
        have h1 : next^[j] a' = b := by
          change next^[j] (next^[k₀ + q * d + 1] a) = b
          rw [← Function.iterate_add_apply]
          convert hnext using 2
          omega
        have hjeq : j = r := hper.2 j r hj hrlt (h1.trans hnr.symm)
        rw [hjeq]
      · rintro rfl
        refine ⟨⟨r, hrlt, rfl⟩, ?_⟩
        have h1 : next^[r] a' = next^[k₀ + q * d + r + 1] a := by
          change next^[r] (next^[k₀ + q * d + 1] a) = _
          rw [← Function.iterate_add_apply]
          congr 1; omega
        rw [← h1, hnr]
    rw [hsingle, Finset.card_singleton]

private lemma fireSteps_list (root : V) (src : A → V) (rev next : Equiv.Perm A)
    (hsrc : ∀ a, src (next a) = src a)
    (L : List V) (c : V → ℕ) (o : V → ℕ) (t : Trees root src rev) :
    ∃ n o' m, FireSteps root src rev next n
      ⟨fun w => c w + L.count w, t.val, o⟩
      ⟨fun w => c w + (if w = root then m else 0),
        (L.foldr (fun v acc => rotor root src rev next hsrc v acc) t).val, o'⟩ := by
  induction L generalizing c o with
  | nil =>
    refine ⟨0, o, 0, ?_⟩
    simpa using FireSteps.refl ⟨c, t.val, o⟩
  | cons v L ih =>
    rcases ih (addChip c v) o with ⟨n1, o1, m1, h1⟩
    have hc1 : (fun w => addChip c v w + L.count w) = (fun w => c w + (v :: L).count w) := by
      ext w
      by_cases hw : w = v
      · subst hw; simp [addChip]; omega
      · simp [addChip, hw, Ne.symm hw]
    rw [hc1] at h1
    let c' : V → ℕ := fun w => c w + (if w = root then m1 else 0)
    have hc2 : (fun w => addChip c v w + (if w = root then m1 else 0)) = addChip c' v := by
      ext w
      by_cases hw : w = v
      · subst hw; simp [addChip, c']; omega
      · simp [addChip, c', hw]
    rw [hc2] at h1
    rcases fireSteps_of_step_iter root src rev next hsrc c' o1 v
        (L.foldr (fun v acc => rotor root src rev next hsrc v acc) t) with ⟨n2, o2, h2⟩
    refine ⟨n1 + n2, o2, m1 + 1, ?_⟩
    have hfin := fireSteps_trans h1 h2
    convert hfin using 2
    · ext w
      by_cases hw : w = root
      · rw [hw]; simp [addChip, c']; omega
      · simp [addChip, c', hw]
    · rfl

private lemma fireSteps_cycle_vertex (root : V) (src : A → V) (rev next : Equiv.Perm A)
    (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b)
    (v : V) (hv : v ≠ root) (t : Trees root src rev) :
    ∃ a : A, t.val v = some a ∧
    FireSteps root src rev next (deg src v)
      ⟨fun w => if w = v then deg src v else 0, t.val, fun _ => 0⟩
      ⟨fun w => (Finset.univ.filter (fun b : A => src b = v ∧ src (rev b) = w)).card,
        t.val, fun w => if w = v then deg src v else 0⟩ := by
  rcases t.2.2.1 v hv with ⟨a, ha, hasrc⟩
  refine ⟨a, ha, ?_⟩
  set d := deg src v
  have hper := next_cycle_period src next hsrc hcyc a
  rw [hasrc] at hper
  suffices ∀ k ≤ d,
      FireSteps root src rev next k
        ⟨fun w => if w = v then d else 0, t.val, fun _ => 0⟩
        ⟨fun w => (if w = v then d - k else 0) +
          ((Finset.range k).filter (fun i => src (rev (next^[i + 1] a)) = w)).card,
          Function.update t.val v (some (next^[k] a)),
          fun w => if w = v then k else 0⟩ by
    have hdone := this d le_rfl
    convert hdone using 2
    · ext w
      simp only [Nat.sub_self, ite_self, zero_add]
      have hbij : Finset.card ((Finset.range d).filter (fun i => src (rev (next^[i + 1] a)) = w)) =
          Finset.card (Finset.univ.filter (fun b : A => src b = v ∧ src (rev b) = w)) := by
        refine Finset.card_bij (fun i _ => next^[i + 1] a) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_range] at hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(src_iterate_next src next hsrc a (i + 1)).trans hasrc, hi.2⟩
        · intro i hi j hj hij
          simp only [Finset.mem_filter, Finset.mem_range] at hi hj
          have hinj : next^[i] a = next^[j] a := by
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hij
            exact next.injective hij
          exact hper.2 i j hi.1 hj.1 hinj
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          have hsrc_symm : src (next.symm b) = v := by
            rw [← hb.1, ← hsrc (next.symm b), Equiv.apply_symm_apply]
          rcases hcyc a (next.symm b) (hasrc.trans hsrc_symm.symm) with ⟨n, hn⟩
          have hdpos : 0 < d := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hasrc⟩⟩
          have hdiv : ∀ q, next^[q * d] a = a := fun q => by
            simpa [hasrc] using next_iterate_mul_deg src next hsrc hcyc a q
          have hmod : next^[n % d] a = next.symm b := by
            rw [← hn]
            conv_rhs => rw [← Nat.div_add_mod n d, mul_comm, add_comm, Function.iterate_add_apply, hdiv]
          have hnext : next^[n % d + 1] a = b := by
            rw [Function.iterate_succ_apply', hmod, Equiv.apply_symm_apply]
          refine ⟨n % d, ?_, hnext⟩
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨Nat.mod_lt n hdpos, by rw [hnext, hb.2]⟩
      exact hbij.symm
    · rw [hper.1, ← ha, Function.update_eq_self]
  intro k
  induction k with
  | zero =>
    intro _
    have h0 : FireSteps root src rev next 0
        ⟨fun w => if w = v then d else 0, t.val, fun _ => 0⟩
        ⟨fun w => if w = v then d else 0, t.val, fun _ => 0⟩ := FireSteps.refl _
    convert h0 using 2
    · ext w; simp only [Nat.sub_zero, Finset.range_zero, Finset.filter_empty, Finset.card_empty, add_zero]
    · simp [ha]
    · ext w; simp
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    set s_k : FireState V A :=
      ⟨fun w => (if w = v then d - k else 0) +
        ((Finset.range k).filter (fun i => src (rev (next^[i + 1] a)) = w)).card,
        Function.update t.val v (some (next^[k] a)),
        fun w => if w = v then k else 0⟩
    have hcpos : 0 < s_k.chips v := by
      simp only [s_k, ↓reduceIte]
      omega
    have hrot : s_k.rot v = some (next^[k] a) := by simp [s_k]
    have hstep : FireStep root src rev next s_k (fireAt src rev next v (next^[k] a) s_k) :=
      FireStep.fire s_k v (next^[k] a) hv hcpos hrot
    have hcomb := fireSteps_trans hprev (FireSteps.step hstep (FireSteps.refl _))
    convert hcomb using 2
    · ext w
      have hci := fireAt_chips_int src rev next v (next^[k] a) s_k hcpos w
      have hcard_succ : ((Finset.range (k + 1)).filter (fun i => src (rev (next^[i + 1] a)) = w)).card =
          ((Finset.range k).filter (fun i => src (rev (next^[i + 1] a)) = w)).card +
          if src (rev (next (next^[k] a))) = w then 1 else 0 := by
        rw [Finset.range_add_one, Finset.filter_insert]
        have hnotmem : k ∉ (Finset.range k).filter (fun i => src (rev (next^[i + 1] a)) = w) := by
          intro h; simp only [Finset.mem_filter, Finset.mem_range] at h; omega
        rw [Function.iterate_succ_apply']
        split_ifs with hcond
        · rw [Finset.card_insert_of_notMem hnotmem]
        · simp
      rw [hcard_succ]
      have hci' : ((fireAt src rev next v (next^[k] a) s_k).chips w : ℤ) =
          (((if w = v then d - k else 0) +
            ((Finset.range k).filter (fun i => src (rev (next^[i + 1] a)) = w)).card : ℕ) : ℤ) -
          (if w = v then 1 else 0) + (if w = src (rev (next (next^[k] a))) then 1 else 0) := hci
      by_cases hwv : w = v
      · rw [if_pos hwv, if_pos hwv] at hci'
        rw [if_pos hwv]
        by_cases hww : w = src (rev (next (next^[k] a)))
        · rw [if_pos hww] at hci'
          rw [if_pos hww.symm]
          omega
        · rw [if_neg hww] at hci'
          rw [if_neg (Ne.symm hww)]
          omega
      · rw [if_neg hwv, if_neg hwv] at hci'
        rw [if_neg hwv]
        by_cases hww : w = src (rev (next (next^[k] a)))
        · rw [if_pos hww] at hci'
          rw [if_pos hww.symm]
          omega
        · rw [if_neg hww] at hci'
          rw [if_neg (Ne.symm hww)]
          omega
    · simp only [fireAt, s_k, Function.update_idem, Function.iterate_succ_apply']
    · ext w
      by_cases hw : w = v
      · subst hw; simp [fireAt, s_k]
      · simp [fireAt, s_k, hw]

private def inCount (src : A → V) (rev next : Equiv.Perm A)
    (ρ : V → Option A) (k : V → ℕ) (v : V) : ℕ :=
  ∑ a : A, if src a = v then
    match ρ (src (rev a)) with
    | none => 0
    | some a₀ => ((Finset.range (k (src (rev a)))).filter (fun i => next^[i + 1] a₀ = rev a)).card
  else 0

private lemma traversed_eq_of_fireSteps (root : V) (src : A → V) (rev next : Equiv.Perm A)
    (hrev : ∀ a, rev (rev a) = a) (hsrc : ∀ a, src (next a) = src a)
    (t : Trees root src rev) (c₀ : V → ℕ)
    (n : ℕ) (s : FireState V A)
    (h : FireSteps root src rev next n ⟨c₀, t.val, fun _ => 0⟩ s) :
    (∀ v, v ≠ root → s.rot v = (t.val v).map (next^[s.odo v])) ∧
    (s.odo root = 0) ∧
    (∀ v, v ≠ root → s.chips v + s.odo v = c₀ v + inCount src rev next t.val s.odo v) := by
  suffices ∀ (k : ℕ) (s₁ s₂ : FireState V A), FireSteps root src rev next k s₁ s₂ →
      (∀ v, v ≠ root → s₁.rot v = (t.val v).map (next^[s₁.odo v])) →
      s₁.odo root = 0 →
      (∀ v, v ≠ root → s₁.chips v + s₁.odo v = c₀ v + inCount src rev next t.val s₁.odo v) →
      (∀ v, v ≠ root → s₂.rot v = (t.val v).map (next^[s₂.odo v])) ∧
      s₂.odo root = 0 ∧
      (∀ v, v ≠ root → s₂.chips v + s₂.odo v = c₀ v + inCount src rev next t.val s₂.odo v) by
    exact this n _ _ h (fun _ _ => by simp) rfl (fun v _ => by
      simp only [add_zero, inCount]
      have h0 : (∑ a : A, if src a = v then
          match t.val (src (rev a)) with
          | none => 0
          | some a₀ => ((Finset.range 0).filter (fun i => next^[i + 1] a₀ = rev a)).card
        else 0) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        split_ifs
        · cases t.val (src (rev a))
          · rfl
          · simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty]
        · rfl
      rw [h0, add_zero])
  intro k s₁ s₂ hsteps
  induction hsteps with
  | refl _ => intro h1 h2 h3; exact ⟨h1, h2, h3⟩
  | @step m s₁ s₂ s₃ hstep _ ih =>
    intro hrot hodo hbal
    cases hstep with
    | fire u a hu hc ha =>
      apply ih
      · intro v hv
        by_cases hvu : v = u
        · rw [hvu]
          have hru := hrot u hu
          rw [ha] at hru
          rcases t.2.2.1 u hu with ⟨a₀, ha₀, _⟩
          rw [ha₀] at hru ⊢
          simp only [Option.map_some, Option.some.injEq] at hru
          simp only [fireAt, Function.update_self, Option.map_some, Function.iterate_succ_apply', hru]
        · simp only [fireAt, Function.update_of_ne hvu]
          exact hrot v hv
      · simp [fireAt, Function.update_of_ne (Ne.symm hu), hodo]
      · intro v hv
        have hbalv := hbal v hv
        have hci := fireAt_chips_int src rev next u a s₁ hc v
        have hlhs : ((fireAt src rev next u a s₁).chips v : ℤ) + ((fireAt src rev next u a s₁).odo v : ℤ) =
            (s₁.chips v : ℤ) + (s₁.odo v : ℤ) + (if v = src (rev (next a)) then 1 else 0) := by
          rw [hci]
          by_cases hvu : v = u
          · subst hvu; simp [fireAt]; omega
          · simp [fireAt, hvu]; omega
        have hru := hrot u hu
        rw [ha] at hru
        rcases t.2.2.1 u hu with ⟨a₀, ha₀, ha₀src⟩
        rw [ha₀] at hru
        simp only [Option.map_some, Option.some.injEq] at hru
        have hasrc : src a = u := by
          rw [hru, src_iterate_next src next hsrc, ha₀src]
        have hterm : ∀ b : A,
            (if src b = v then
              match t.val (src (rev b)) with
              | none => 0
              | some a₁ => ((Finset.range ((fireAt src rev next u a s₁).odo (src (rev b)))).filter
                  (fun i => next^[i + 1] a₁ = rev b)).card
            else 0) =
            (if src b = v then
              match t.val (src (rev b)) with
              | none => 0
              | some a₁ => ((Finset.range (s₁.odo (src (rev b)))).filter
                  (fun i => next^[i + 1] a₁ = rev b)).card
            else 0) + (if b = rev (next a) ∧ src b = v then 1 else 0) := by
          intro b
          by_cases hbv : src b = v
          · simp only [hbv, ↓reduceIte, and_true]
            by_cases hbu : src (rev b) = u
            · rw [hbu, ha₀]
              simp only [fireAt, Function.update_self]
              have hnotmem : s₁.odo u ∉ (Finset.range (s₁.odo u)).filter (fun i => next^[i + 1] a₀ = rev b) := by
                intro h; simp only [Finset.mem_filter, Finset.mem_range] at h; omega
              have hnext_eq : next^[s₁.odo u + 1] a₀ = next a := by
                rw [Function.iterate_succ_apply', hru]
              rw [Finset.range_add_one, Finset.filter_insert, hnext_eq]
              have hiff : (next a = rev b) ↔ (b = rev (next a)) := by
                constructor
                · intro h; rw [h, hrev]
                · intro h; rw [h, hrev]
              by_cases hba : b = rev (next a)
              · have h1 : next a = rev b := hiff.mpr hba
                rw [if_pos h1, if_pos hba, Finset.card_insert_of_notMem hnotmem]
              · have h1 : ¬(next a = rev b) := fun h => hba (hiff.mp h)
                rw [if_neg h1, if_neg hba, add_zero]
            · have hne : b ≠ rev (next a) := by
                intro h
                subst h
                rw [hrev, hsrc, hasrc] at hbu
                exact hbu rfl
              simp only [fireAt, Function.update_of_ne hbu, hne, ↓reduceIte, add_zero]
          · simp [hbv]
        have hrhs : inCount src rev next t.val (fireAt src rev next u a s₁).odo v =
            inCount src rev next t.val s₁.odo v + (if v = src (rev (next a)) then 1 else 0) := by
          unfold inCount
          simp_rw [hterm, Finset.sum_add_distrib]
          congr 1
          have hsum_single : (∑ b : A, if b = rev (next a) ∧ src b = v then 1 else 0) =
              if src (rev (next a)) = v then 1 else 0 := by
            rw [Finset.sum_eq_single (rev (next a))]
            · simp
            · intro b _ hb; simp [hb]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hsum_single]
          by_cases h : v = src (rev (next a))
          · simp [h]
          · simp [h, Ne.symm h]
        by_cases hvw : v = src (rev (next a))
        · simp only [hvw, ↓reduceIte] at hbalv hlhs hrhs ⊢; omega
        · simp only [hvw, ↓reduceIte] at hlhs hrhs; omega

end MultiChip

section ActionAndKernel

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]

private noncomputable def rotorSubgroup (root : V) (src : A → V) (rev next : Equiv.Perm A)
    (hsrc : ∀ a, src (next a) = src a) : Subgroup (Equiv.Perm (Trees root src rev)) :=
  Subgroup.closure (Set.range (rotor root src rev next hsrc))

private lemma rotorSubgroup_comm (root : V) (src : A → V) (rev next : Equiv.Perm A)
    (hsrc : ∀ a, src (next a) = src a)
    (x y : rotorSubgroup root src rev next hsrc) : x * y = y * x := by
  apply Subtype.ext
  change x.val * y.val = y.val * x.val
  have hx := x.2
  have hy := y.2
  refine Subgroup.closure_induction
    (p := fun a _ => Commute a y.val) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨u, rfl⟩
    refine Subgroup.closure_induction
      (p := fun b _ => Commute (rotor root src rev next hsrc u) b) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨v, rfl⟩
      exact rotor_comm root src rev next hsrc u v
    · exact Commute.one_right _
    · intro a b _ _ ha hb; exact ha.mul_right hb
    · intro a _ ha; exact ha.inv_right
  · exact Commute.one_left _
  · intro a b _ _ ha hb; exact ha.mul_left hb
  · intro a _ ha; exact ha.inv_left

private noncomputable def rotorCommGroup (root : V) (src : A → V) (rev next : Equiv.Perm A)
    (hsrc : ∀ a, src (next a) = src a) : CommGroup (rotorSubgroup root src rev next hsrc) :=
  { (inferInstance : Group (rotorSubgroup root src rev next hsrc)) with
    mul_comm := rotorSubgroup_comm root src rev next hsrc }

private noncomputable def actHom (root : V) (src : A → V) (rev next : Equiv.Perm A)
    (hsrc : ∀ a, src (next a) = src a) :
    Multiplicative (V → ℤ) →* Equiv.Perm (Trees root src rev) :=
  letI : CommGroup (rotorSubgroup root src rev next hsrc) :=
    rotorCommGroup root src rev next hsrc
  { toFun := fun d =>
      (∏ v : V, (⟨rotor root src rev next hsrc v, Subgroup.subset_closure ⟨v, rfl⟩⟩ :
        rotorSubgroup root src rev next hsrc) ^ (Multiplicative.toAdd d v)).val
    map_one' := by
      have h : (∏ v : V, (⟨rotor root src rev next hsrc v, Subgroup.subset_closure ⟨v, rfl⟩⟩ :
          rotorSubgroup root src rev next hsrc) ^ (Multiplicative.toAdd (1 : Multiplicative (V → ℤ)) v)) = 1 := by
        simp only [toAdd_one, Pi.zero_apply, zpow_zero]
        exact Finset.prod_const_one
      exact congrArg Subtype.val h
    map_mul' := fun d₁ d₂ => by
      change (∏ v : V, (⟨rotor root src rev next hsrc v, Subgroup.subset_closure ⟨v, rfl⟩⟩ :
        rotorSubgroup root src rev next hsrc) ^ (Multiplicative.toAdd d₁ v + Multiplicative.toAdd d₂ v)).val = _
      have h1 : (∏ v : V, (⟨rotor root src rev next hsrc v, Subgroup.subset_closure ⟨v, rfl⟩⟩ :
          rotorSubgroup root src rev next hsrc) ^ (Multiplicative.toAdd d₁ v + Multiplicative.toAdd d₂ v)) =
          ∏ v : V, ((⟨rotor root src rev next hsrc v, Subgroup.subset_closure ⟨v, rfl⟩⟩ :
          rotorSubgroup root src rev next hsrc) ^ (Multiplicative.toAdd d₁ v) *
          (⟨rotor root src rev next hsrc v, Subgroup.subset_closure ⟨v, rfl⟩⟩ :
          rotorSubgroup root src rev next hsrc) ^ (Multiplicative.toAdd d₂ v)) :=
        Finset.prod_congr rfl fun v _ => zpow_add _ _ _
      have h2 : (∏ v : V, ((⟨rotor root src rev next hsrc v, Subgroup.subset_closure ⟨v, rfl⟩⟩ :
          rotorSubgroup root src rev next hsrc) ^ (Multiplicative.toAdd d₁ v) *
          (⟨rotor root src rev next hsrc v, Subgroup.subset_closure ⟨v, rfl⟩⟩ :
          rotorSubgroup root src rev next hsrc) ^ (Multiplicative.toAdd d₂ v))) =
          (∏ v : V, (⟨rotor root src rev next hsrc v, Subgroup.subset_closure ⟨v, rfl⟩⟩ :
          rotorSubgroup root src rev next hsrc) ^ (Multiplicative.toAdd d₁ v)) *
          (∏ v : V, (⟨rotor root src rev next hsrc v, Subgroup.subset_closure ⟨v, rfl⟩⟩ :
          rotorSubgroup root src rev next hsrc) ^ (Multiplicative.toAdd d₂ v)) :=
        Finset.prod_mul_distrib
      exact congrArg Subtype.val (h1.trans h2) }

private lemma actHom_unit (root : V) (src : A → V) (rev next : Equiv.Perm A)
    (hsrc : ∀ a, src (next a) = src a) (v : V) :
    actHom root src rev next hsrc (Multiplicative.ofAdd (fun w : V => if w = v then (1 : ℤ) else 0)) =
      rotor root src rev next hsrc v := by
  let _ : CommGroup (rotorSubgroup root src rev next hsrc) :=
    rotorCommGroup root src rev next hsrc
  unfold actHom
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  have hprod : (∏ w : V, (⟨rotor root src rev next hsrc w, Subgroup.subset_closure ⟨w, rfl⟩⟩ :
      rotorSubgroup root src rev next hsrc) ^ (if w = v then (1 : ℤ) else 0)) =
      ⟨rotor root src rev next hsrc v, Subgroup.subset_closure ⟨v, rfl⟩⟩ := by
    rw [Finset.prod_eq_single v]
    · apply Subtype.ext; simp
    · intro w _ hw; apply Subtype.ext; simp [hw]; rfl
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hprod]

private lemma actHom_root_indep (root : V) (src : A → V) (rev next : Equiv.Perm A)
    (hsrc : ∀ a, src (next a) = src a) (d₁ d₂ : V → ℤ)
    (h : ∀ v, v ≠ root → d₁ v = d₂ v) :
    actHom root src rev next hsrc (Multiplicative.ofAdd d₁) =
    actHom root src rev next hsrc (Multiplicative.ofAdd d₂) := by
  let _ : CommGroup (rotorSubgroup root src rev next hsrc) :=
    rotorCommGroup root src rev next hsrc
  unfold actHom
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases hv : v = root
  · rw [hv]
    apply Subtype.ext
    change (rotor root src rev next hsrc root) ^ d₁ root = (rotor root src rev next hsrc root) ^ d₂ root
    rw [rotor_root, one_zpow, one_zpow]
  · rw [h v hv]

private lemma foldr_eq_actHom (root : V) (src : A → V) (rev next : Equiv.Perm A)
    (hsrc : ∀ a, src (next a) = src a) (L : List V) (t : Trees root src rev) :
    L.foldr (fun v acc => rotor root src rev next hsrc v acc) t =
      actHom root src rev next hsrc (Multiplicative.ofAdd (fun w => (L.count w : ℤ))) t := by
  induction L with
  | nil =>
    have h0 : (fun w : V => (([] : List V).count w : ℤ)) = 0 := by ext w; simp
    rw [h0]
    simp [ofAdd_zero]
  | cons v L ih =>
    simp only [List.foldr_cons, ih]
    have hadd : (fun w : V => ((v :: L).count w : ℤ)) =
        (fun w : V => if w = v then (1 : ℤ) else 0) + (fun w : V => (L.count w : ℤ)) := by
      ext w
      simp only [Pi.add_apply, List.count_cons]
      by_cases hw : w = v
      · subst hw; simp; omega
      · simp [hw, Ne.symm hw]
    rw [hadd, ofAdd_add, map_mul, actHom_unit]
    rfl

private noncomputable def listOfChips (c : V → ℕ) : List V :=
  Finset.univ.toList.flatMap (fun w => List.replicate (c w) w)

private lemma count_flatMap_replicate (c : V → ℕ) (w : V) :
    ∀ (l : List V), l.Nodup →
      (l.flatMap (fun x => List.replicate (c x) x)).count w = if w ∈ l then c w else 0 := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a t ih =>
    intro hnd
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, List.count_append, ih hnd.2]
    have hrep : (List.replicate (c a) a).count w = if w = a then c w else 0 := by
      by_cases h : w = a
      · subst h
        simp only [↓reduceIte]
        induction c w with
        | zero => rfl
        | succ n ih2 => simp [List.replicate_succ, ih2]
      · simp only [h, ↓reduceIte]
        induction c a with
        | zero => rfl
        | succ n ih2 => simp [List.replicate_succ, Ne.symm h, ih2]
    rw [hrep]
    by_cases hwa : w = a
    · subst hwa; simp [hnd.1]
    · simp [hwa]

private lemma count_listOfChips (c : V → ℕ) (w : V) :
    (listOfChips c).count w = c w := by
  unfold listOfChips
  rw [count_flatMap_replicate c w Finset.univ.toList (Finset.nodup_toList _)]
  simp [Finset.mem_toList]

private lemma actHom_lap_unit (root : V) (src : A → V) (rev next : Equiv.Perm A)
    (hrev : ∀ a, rev (rev a) = a) (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b)
    (v : V) (hv : v ≠ root) :
    actHom root src rev next hsrc
      (Multiplicative.ofAdd (lap src rev (fun w => if w = v then (1 : ℤ) else 0))) = 1 := by
  let c₁ : V → ℕ := fun w => if w = v then deg src v else 0
  let c₂ : V → ℕ := fun w => (Finset.univ.filter (fun b : A => src b = v ∧ src (rev b) = w)).card
  have hlap : lap src rev (fun w => if w = v then (1 : ℤ) else 0) =
      (fun w => (c₁ w : ℤ)) - (fun w => (c₂ w : ℤ)) := by
    ext w
    simp only [lap, Pi.sub_apply, c₁, c₂]
    have hsplit : (∑ a : A, if src a = w then (if w = v then (1 : ℤ) else 0) - (if src (rev a) = v then 1 else 0) else 0) =
        (∑ a : A, if src a = w ∧ w = v then (1 : ℤ) else 0) -
        (∑ a : A, if src a = w ∧ src (rev a) = v then (1 : ℤ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h1 : src a = w <;> by_cases h2 : w = v <;> by_cases h3 : src (rev a) = v <;> simp [h1, h2, h3]
    rw [hsplit]
    congr 1
    · by_cases hwv : w = v
      · subst hwv
        simp only [and_true, ↓reduceIte, deg]
        rw [Finset.card_filter]
        push_cast; rfl
      · simp [hwv]
    · have hrev_sum := Equiv.sum_comp rev (fun b : A => if src b = v ∧ src (rev b) = w then (1 : ℤ) else 0)
      rw [Finset.card_filter]
      push_cast
      rw [← hrev_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hrev]
      by_cases h1 : src a = w <;> by_cases h2 : src (rev a) = v <;> simp [h1, h2]
  rw [hlap, sub_eq_add_neg, ofAdd_add, map_mul, ofAdd_neg, map_inv, mul_inv_eq_one]
  ext t
  apply Subtype.ext
  change (actHom root src rev next hsrc (Multiplicative.ofAdd (fun w => (c₁ w : ℤ))) t).val =
    (actHom root src rev next hsrc (Multiplicative.ofAdd (fun w => (c₂ w : ℤ))) t).val
  rcases fireSteps_cycle_vertex root src rev next hsrc hcyc v hv t with ⟨_, _, hcyc_steps⟩
  rcases fireSteps_list root src rev next hsrc (listOfChips c₁) (fun _ => 0) (fun _ => 0) t with ⟨n1, o1, m1, h1⟩
  rcases fireSteps_list root src rev next hsrc (listOfChips c₂) (fun _ => 0)
    (fun w => if w = v then deg src v else 0) t with ⟨n2, o2, m2, h2⟩
  have hc1 : (fun w => 0 + (listOfChips c₁).count w) = c₁ := by ext w; simp [count_listOfChips]
  have hc2 : (fun w => 0 + (listOfChips c₂).count w) = c₂ := by ext w; simp [count_listOfChips]
  rw [hc1] at h1
  rw [hc2] at h2
  have hcomb := fireSteps_trans hcyc_steps h2
  have hnf1 : NormalForm root ⟨fun w => 0 + (if w = root then m1 else 0),
      ((listOfChips c₁).foldr (fun v acc => rotor root src rev next hsrc v acc) t).val, o1⟩ := by
    intro w hw; simp [hw]
  have hnf2 : NormalForm root ⟨fun w => 0 + (if w = root then m2 else 0),
      ((listOfChips c₂).foldr (fun v acc => rotor root src rev next hsrc v acc) t).val, o2⟩ := by
    intro w hw; simp [hw]
  have heq := fireSteps_unique_normal h1 hnf1 hcomb hnf2
  have hrot := congrArg FireState.rot heq
  rw [foldr_eq_actHom, foldr_eq_actHom] at hrot
  simpa [count_listOfChips] using hrot

private lemma actHom_lap (root : V) (src : A → V) (rev next : Equiv.Perm A)
    (hrev : ∀ a, rev (rev a) = a) (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b) (f : V → ℤ) :
    actHom root src rev next hsrc (Multiplicative.ofAdd (lap src rev f)) = 1 := by
  have hdecomp : f = (fun _ => f root) +
      ∑ v ∈ Finset.univ.erase root, (fun w => (f v - f root) * (if w = v then (1 : ℤ) else 0)) := by
    ext w
    simp only [Pi.add_apply, Finset.sum_apply]
    by_cases hw : w = root
    · rw [hw]
      have h0 : ∑ v ∈ Finset.univ.erase root, (f v - f root) * (if root = v then (1 : ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        have hne : root ≠ v := Ne.symm (Finset.mem_erase.mp hv).1
        simp [hne]
      rw [h0, add_zero]
    · rw [Finset.sum_eq_single w]
      · simp
      · intro v _ hvw; simp [Ne.symm hvw]
      · intro h; exact (h (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩)).elim
  have hlap_sum : ∀ (S : Finset V) (g : V → V → ℤ),
      lap src rev (∑ v ∈ S, g v) = ∑ v ∈ S, lap src rev (g v) := by
    intro S g
    classical
    induction S using Finset.induction_on with
    | empty => ext w; simp [lap]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, lap_add, ih]
  rw [hdecomp, lap_add, lap_const, zero_add, hlap_sum]
  have hprod : ∀ (S : Finset V), (∀ v ∈ S, v ≠ root) →
      actHom root src rev next hsrc
        (Multiplicative.ofAdd (∑ v ∈ S, lap src rev (fun w => (f v - f root) * (if w = v then (1 : ℤ) else 0)))) = 1 := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => intro _; simp [ofAdd_zero]
    | insert a s ha ih =>
      intro hne
      rw [Finset.sum_insert ha, ofAdd_add, map_mul, ih (fun v hv => hne v (Finset.mem_insert_of_mem hv)), mul_one]
      rw [lap_smul]
      have hsmul : ∀ (k : ℤ) (g : V → ℤ),
          actHom root src rev next hsrc (Multiplicative.ofAdd (fun w => k * g w)) =
          (actHom root src rev next hsrc (Multiplicative.ofAdd g)) ^ k := by
        intro k g
        have : (fun w => k * g w) = k • g := rfl
        rw [this, ofAdd_zsmul, map_zpow]
      rw [hsmul, actHom_lap_unit root src rev next hrev hsrc hcyc a (hne a (Finset.mem_insert_self _ _)), one_zpow]
  exact hprod (Finset.univ.erase root) (fun v hv => (Finset.mem_erase.mp hv).1)

private lemma actHom_eq_self_imp_lap (root : V) (src : A → V) (rev next : Equiv.Perm A)
    (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (adj src rev) root v)
    (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b)
    (d : V → ℤ) (t : Trees root src rev)
    (hfix : actHom root src rev next hsrc (Multiplicative.ofAdd d) t = t) :
    ∃ q : V → ℤ, q root = 0 ∧ ∀ v, v ≠ root → d v = lap src rev q v := by
  rcases exists_superharmonic root src rev hrev hconn with ⟨hsup, hsup_root, hsup_pos⟩
  let K : ℕ := ∑ v : V, Int.natAbs (d v)
  have hnonneg : ∀ v, v ≠ root → 0 ≤ d v + (K : ℤ) * lap src rev (fun w => (hsup w : ℤ)) v := by
    intro v hv
    have h1 := hsup_pos v hv
    have h2 : (Int.natAbs (d v) : ℤ) ≤ (K : ℤ) := by
      exact_mod_cast (Finset.single_le_sum (f := fun w => Int.natAbs (d w)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    have h3 : -d v ≤ (Int.natAbs (d v) : ℤ) := by
      have := neg_le_abs (d v)
      rwa [Int.abs_eq_natAbs] at this
    nlinarith
  let c : V → ℕ := fun v => if v = root then 0 else (d v + (K : ℤ) * lap src rev (fun w => (hsup w : ℤ)) v).toNat
  have hc_int : ∀ v, v ≠ root → (c v : ℤ) = d v + (K : ℤ) * lap src rev (fun w => (hsup w : ℤ)) v := by
    intro v hv
    simp only [c, hv, ↓reduceIte]
    exact Int.toNat_of_nonneg (hnonneg v hv)
  have hact_c : actHom root src rev next hsrc (Multiplicative.ofAdd (fun v => (c v : ℤ))) =
      actHom root src rev next hsrc (Multiplicative.ofAdd d) := by
    have h1 : actHom root src rev next hsrc (Multiplicative.ofAdd (fun v => (c v : ℤ))) =
        actHom root src rev next hsrc (Multiplicative.ofAdd (d + lap src rev (fun w => (K : ℤ) * (hsup w : ℤ)))) := by
      apply actHom_root_indep
      intro v hv
      rw [hc_int v hv, Pi.add_apply, lap_smul]
    rw [h1, ofAdd_add, map_mul, actHom_lap root src rev next hrev hsrc hcyc, mul_one]
  rcases fireSteps_list root src rev next hsrc (listOfChips c) (fun _ => 0) (fun _ => 0) t with ⟨n, o, m, hsteps⟩
  have hc0 : (fun w => 0 + (listOfChips c).count w) = c := by ext w; simp [count_listOfChips]
  rw [hc0] at hsteps
  have hrot_t : ((listOfChips c).foldr (fun v acc => rotor root src rev next hsrc v acc) t).val = t.val := by
    rw [foldr_eq_actHom]
    have : (fun w => ((listOfChips c).count w : ℤ)) = (fun w => (c w : ℤ)) := by
      ext w; simp [count_listOfChips]
    rw [this, hact_c, hfix]
  rw [hrot_t] at hsteps
  rcases traversed_eq_of_fireSteps root src rev next hrev hsrc t c n _ hsteps with ⟨hrot, horoot, hbal⟩
  have hdvd : ∀ v, v ≠ root → deg src v ∣ o v := by
    intro v hv
    have hrv := hrot v hv
    dsimp only at hrv
    rcases t.2.2.1 v hv with ⟨a₀, ha₀, ha₀src⟩
    rw [ha₀] at hrv
    simp only [Option.map_some, Option.some.injEq] at hrv
    have hd := next_dvd_of_eq src next hsrc hcyc a₀ (o v) hrv.symm
    rwa [ha₀src] at hd
  let q₀ : V → ℕ := fun v => if v = root then 0 else o v / deg src v
  have ho_eq : ∀ v, o v = q₀ v * deg src v := by
    intro v
    by_cases hv : v = root
    · rw [hv]
      dsimp only at horoot
      simp [q₀, horoot]
    · simp only [q₀, hv, ↓reduceIte]
      exact (Nat.div_mul_cancel (hdvd v hv)).symm
  have hin : ∀ v, v ≠ root → inCount src rev next t.val o v =
      ∑ a : A, if src a = v then q₀ (src (rev a)) else 0 := by
    intro v hv
    unfold inCount
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hav : src a = v
    · simp only [hav, ↓reduceIte]
      by_cases hrev_root : src (rev a) = root
      · rw [hrev_root, t.2.1]
        simp [q₀]
      · rcases t.2.2.1 (src (rev a)) hrev_root with ⟨a₀, ha₀, ha₀src⟩
        rw [ha₀, ho_eq (src (rev a))]
        dsimp only
        have hfilt := filter_range_add_mul_deg src next hsrc hcyc a₀ (rev a) ha₀src.symm 0 (q₀ (src (rev a)))
        rw [ha₀src, zero_add] at hfilt
        simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, zero_add] at hfilt
        convert hfilt
    · simp [hav]
  refine ⟨fun w => (q₀ w : ℤ) - (K : ℤ) * (hsup w : ℤ), by simp [q₀, hsup_root], ?_⟩
  intro v hv
  have hbalv := hbal v hv
  simp only [hv, ↓reduceIte, zero_add] at hbalv
  rw [hin v hv, ho_eq v] at hbalv
  have hlap_q0 : lap src rev (fun w => (q₀ w : ℤ)) v = (c v : ℤ) := by
    unfold lap
    have hsplit : (∑ a : A, if src a = v then (q₀ v : ℤ) - (q₀ (src (rev a)) : ℤ) else 0) =
        (∑ a : A, if src a = v then (q₀ v : ℤ) else 0) -
        (∑ a : A, if src a = v then (q₀ (src (rev a)) : ℤ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> ring
    rw [hsplit]
    have h1 : (∑ a : A, if src a = v then (q₀ v : ℤ) else 0) = ((q₀ v * deg src v : ℕ) : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, deg]
      push_cast; ring
    have h2 : (∑ a : A, if src a = v then (q₀ (src (rev a)) : ℤ) else 0) =
        ((∑ a : A, if src a = v then q₀ (src (rev a)) else 0 : ℕ) : ℤ) := by
      push_cast
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> rfl
    rw [h1, h2]
    omega
  change d v = lap src rev ((fun w => (q₀ w : ℤ)) - (fun w => (K : ℤ) * (hsup w : ℤ))) v
  rw [lap_sub, Pi.sub_apply, hlap_q0, lap_smul, hc_int v hv]
  ring

private lemma greedy_fire_bounded (root : V) (src : A → V) (rev next : Equiv.Perm A)
    (hrev : ∀ a, rev (rev a) = a) (hsrc : ∀ a, src (next a) = src a)
    (t : Trees root src rev) (c k : V → ℕ) :
    ∀ (m : ℕ) (n : ℕ) (s : FireState V A),
      FireSteps root src rev next n ⟨c, t.val, fun _ => 0⟩ s →
      (∀ v, s.odo v ≤ k v) →
      (∑ v : V, (k v - s.odo v)) = m →
      ∃ n' s', FireSteps root src rev next n' ⟨c, t.val, fun _ => 0⟩ s' ∧
        (∀ v, s'.odo v ≤ k v) ∧
        (∀ v, v ≠ root → s'.odo v < k v → s'.chips v = 0) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro n s hsteps hle hsum
    by_cases hex : ∃ v, v ≠ root ∧ s.odo v < k v ∧ 0 < s.chips v
    · rcases hex with ⟨v, hv, hlt, hcpos⟩
      have hrot_inv := (traversed_eq_of_fireSteps root src rev next hrev hsrc t c n s hsteps).1 v hv
      rcases t.2.2.1 v hv with ⟨a₀, ha₀, _⟩
      rw [ha₀, Option.map_some] at hrot_inv
      have hfire : FireStep root src rev next s (fireAt src rev next v (next^[s.odo v] a₀) s) :=
        FireStep.fire s v (next^[s.odo v] a₀) hv hcpos hrot_inv
      set s' := fireAt src rev next v (next^[s.odo v] a₀) s
      have hsteps' := fireSteps_trans hsteps (FireSteps.step hfire (FireSteps.refl _))
      have hle' : ∀ w, s'.odo w ≤ k w := by
        intro w
        by_cases hwv : w = v
        · subst hwv; simp only [s', fireAt, Function.update_self]; omega
        · simp only [s', fireAt, Function.update_of_ne hwv]; exact hle w
      have hsum' : (∑ w : V, (k w - s'.odo w)) + 1 = m := by
        rw [← hsum]
        have hdiff : ∀ w : V, k w - s.odo w = (k w - s'.odo w) + if w = v then 1 else 0 := by
          intro w
          by_cases hwv : w = v
          · subst hwv; simp only [s', fireAt, Function.update_self, ↓reduceIte]; omega
          · simp only [s', fireAt, Function.update_of_ne hwv, hwv, ↓reduceIte, add_zero]
        conv_rhs =>
          arg 2
          ext w
          rw [hdiff w]
        rw [Finset.sum_add_distrib]
        simp
      exact ih (∑ w : V, (k w - s'.odo w)) (by omega) (n + 1) s' hsteps' hle' rfl
    · refine ⟨n, s, hsteps, hle, ?_⟩
      intro v hv hlt
      by_contra hne
      exact hex ⟨v, hv, hlt, Nat.pos_of_ne_zero hne⟩

private lemma actHom_transitive (root : V) (src : A → V) (rev next : Equiv.Perm A)
    (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (adj src rev) root v)
    (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b)
    (t u : Trees root src rev) :
    ∃ d : V → ℤ, actHom root src rev next hsrc (Multiplicative.ofAdd d) t = u := by
  classical
  have hk0_ex : ∀ v : V, v ≠ root → ∃ n : ℕ, (t.val v).map (next^[n]) = u.val v := by
    intro v hv
    rcases t.2.2.1 v hv with ⟨a_t, ha_t, ha_tsrc⟩
    rcases u.2.2.1 v hv with ⟨a_u, ha_u, ha_usrc⟩
    rcases hcyc a_t a_u (ha_tsrc.trans ha_usrc.symm) with ⟨n, hn⟩
    exact ⟨n, by rw [ha_t, ha_u, Option.map_some, hn]⟩
  let k₀ : V → ℕ := fun v => if hv : v = root then 0 else Classical.choose (hk0_ex v hv)
  have hk0_spec : ∀ v, v ≠ root → (t.val v).map (next^[k₀ v]) = u.val v := by
    intro v hv
    simp only [k₀, hv, ↓reduceDIte]
    exact Classical.choose_spec (hk0_ex v hv)
  rcases exists_superharmonic root src rev hrev hconn with ⟨hsup, hsup_root, hsup_pos⟩
  let M : ℕ := ∑ v : V, inCount src rev next t.val k₀ v
  let q : V → ℕ := fun v => M * hsup v
  let k : V → ℕ := fun v => if v = root then 0 else k₀ v + q v * deg src v
  have hk_rot : ∀ v, v ≠ root → (t.val v).map (next^[k v]) = u.val v := by
    intro v hv
    rcases t.2.2.1 v hv with ⟨a_t, ha_t, ha_tsrc⟩
    have h1 := hk0_spec v hv
    rw [ha_t, Option.map_some] at h1 ⊢
    simp only [k, hv, ↓reduceIte]
    rw [Function.iterate_add_apply]
    have hmul : next^[q v * deg src v] a_t = a_t := by
      simpa [ha_tsrc] using next_iterate_mul_deg src next hsrc hcyc a_t (q v)
    rw [hmul, h1]
  have hin_k : ∀ v, v ≠ root → inCount src rev next t.val k v =
      inCount src rev next t.val k₀ v + ∑ a : A, if src a = v then q (src (rev a)) else 0 := by
    intro v hv
    unfold inCount
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hav : src a = v
    · simp only [hav, ↓reduceIte]
      by_cases hrr : src (rev a) = root
      · rw [hrr, t.2.1]; simp [q, hsup_root]
      · rcases t.2.2.1 (src (rev a)) hrr with ⟨a₀, ha₀, ha₀src⟩
        rw [ha₀]
        dsimp only
        simp only [k, hrr, ↓reduceIte]
        have hfilt := filter_range_add_mul_deg src next hsrc hcyc a₀ (rev a) ha₀src.symm (k₀ (src (rev a))) (q (src (rev a)))
        rw [ha₀src] at hfilt
        convert hfilt
    · simp [hav]
  have hin_le_k : ∀ v, v ≠ root → inCount src rev next t.val k v ≤ k v := by
    intro v hv
    rw [hin_k v hv]
    simp only [k, hv, ↓reduceIte]
    have hlap_q : lap src rev (fun w => (q w : ℤ)) v =
        ((q v * deg src v : ℕ) : ℤ) - ((∑ a : A, if src a = v then q (src (rev a)) else 0 : ℕ) : ℤ) := by
      unfold lap
      have hsplit : (∑ a : A, if src a = v then (q v : ℤ) - (q (src (rev a)) : ℤ) else 0) =
          (∑ a : A, if src a = v then (q v : ℤ) else 0) -
          (∑ a : A, if src a = v then (q (src (rev a)) : ℤ) else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> ring
      rw [hsplit]
      congr 1
      · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, deg]; push_cast; ring
      · push_cast; refine Finset.sum_congr rfl fun a _ => ?_; split_ifs <;> rfl
    have hM_le : (M : ℤ) ≤ lap src rev (fun w => (q w : ℤ)) v := by
      have hq : (fun w => (q w : ℤ)) = fun w => (M : ℤ) * (hsup w : ℤ) := by
        ext w; simp [q]
      rw [hq, lap_smul]
      have := hsup_pos v hv
      nlinarith
    have hinc_le_M : inCount src rev next t.val k₀ v ≤ M :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    omega
  let c : V → ℕ := fun v => if v = root then 0 else k v - inCount src rev next t.val k v
  rcases greedy_fire_bounded root src rev next hrev hsrc t c k (∑ v : V, k v) 0 ⟨c, t.val, fun _ => 0⟩
      (FireSteps.refl _) (fun _ => Nat.zero_le _) (by simp) with ⟨n', s', hsteps', hle', hzero'⟩
  rcases traversed_eq_of_fireSteps root src rev next hrev hsrc t c n' s' hsteps' with ⟨hrot', horoot', hbal'⟩
  have hodo_eq_k : ∀ v, s'.odo v = k v := by
    by_contra hne_all
    push Not at hne_all
    let S : Finset V := Finset.univ.filter (fun v => v ≠ root ∧ s'.odo v < k v)
    have hS_ne : S.Nonempty := by
      rcases hne_all with ⟨v, hv⟩
      have hv_ne : v ≠ root := by
        intro h; subst h; simp [k, horoot'] at hv
      have hlt : s'.odo v < k v := lt_of_le_of_ne (hle' v) hv
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_ne, hlt⟩⟩
    let remCount : A → ℕ := fun b =>
      match t.val (src b) with
      | none => 0
      | some a₀ => ((Finset.Ico (s'.odo (src b)) (k (src b))).filter (fun i => next^[i + 1] a₀ = b)).card
    have hrem_split : ∀ v, v ≠ root →
        inCount src rev next t.val k v = inCount src rev next t.val s'.odo v +
          ∑ a : A, if src a = v then remCount (rev a) else 0 := by
      intro v hv
      unfold inCount
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hav : src a = v
      · simp only [hav, ↓reduceIte, remCount]
        cases hta : t.val (src (rev a)) with
        | none => simp
        | some a₀ =>
          have hdisj : Disjoint (Finset.range (s'.odo (src (rev a))))
              (Finset.Ico (s'.odo (src (rev a))) (k (src (rev a)))) := by
            rw [Finset.disjoint_left]
            intro i hi1 hi2
            simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2
            omega
          have hunion : Finset.range (k (src (rev a))) =
              Finset.range (s'.odo (src (rev a))) ∪ Finset.Ico (s'.odo (src (rev a))) (k (src (rev a))) := by
            ext i
            simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
            have := hle' (src (rev a))
            omega
          have hcard := Finset.card_union_of_disjoint
            (Finset.disjoint_filter_filter (p := fun i => next^[i + 1] a₀ = rev a)
              (q := fun i => next^[i + 1] a₀ = rev a) hdisj)
          rw [← Finset.filter_union, ← hunion] at hcard
          dsimp only
          convert hcard
      · simp [hav]
    have hS_bal : ∀ v ∈ S, k v - s'.odo v = ∑ a : A, if src a = v then remCount (rev a) else 0 := by
      intro v hv
      have hv' := (Finset.mem_filter.mp hv).2
      have hcz : s'.chips v = 0 := hzero' v hv'.1 hv'.2
      have hbv := hbal' v hv'.1
      rw [hcz, zero_add] at hbv
      have hcv : c v + inCount src rev next t.val k v = k v := by
        simp only [c, hv'.1, ↓reduceIte]
        exact Nat.sub_add_cancel (hin_le_k v hv'.1)
      have hsp := hrem_split v hv'.1
      omega
    have hrem_sum_out : ∀ w : V, (∑ b : A, if src b = w then remCount b else 0) = k w - s'.odo w := by
      intro w
      by_cases hw : w = root
      · rw [hw]
        have h0 : ∀ b : A, src b = root → remCount b = 0 := fun b hb => by
          simp [remCount, hb, t.2.1]
        have : ∑ b : A, (if src b = root then remCount b else 0) = 0 := by
          refine Finset.sum_eq_zero fun b _ => ?_
          split_ifs with hb
          · exact h0 b hb
          · rfl
        rw [this]; simp [k]
      · rcases t.2.2.1 w hw with ⟨a₀, ha₀, ha₀src⟩
        have hcard_eq : (∑ b : A, if src b = w then remCount b else 0) =
            (Finset.Ico (s'.odo w) (k w)).card := by
          rw [← Finset.sum_filter]
          have h1 : ∀ b ∈ Finset.univ.filter (fun b : A => src b = w),
              remCount b = ((Finset.Ico (s'.odo w) (k w)).filter (fun i => next^[i + 1] a₀ = b)).card := by
            intro b hb
            have hbw : src b = w := (Finset.mem_filter.mp hb).2
            simp only [remCount, hbw, ha₀]
          rw [Finset.sum_congr rfl h1]
          rw [← Finset.card_biUnion]
          · congr 1
            ext i
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨_, _, hi, _⟩; exact hi
            · intro hi
              refine ⟨next^[i + 1] a₀, ?_, hi, rfl⟩
              exact (src_iterate_next src next hsrc a₀ (i + 1)).trans ha₀src
          · intro b₁ _ b₂ _ hne
            simp only [Function.onFun, Finset.disjoint_left]
            intro i hi1 hi2
            simp only [Finset.mem_filter] at hi1 hi2
            exact hne (hi1.2.symm.trans hi2.2)
        rw [hcard_eq, Nat.card_Ico]
    have hsum_eq1 : ∑ v ∈ S, (k v - s'.odo v) =
        ∑ b : A, if src (rev b) ∈ S then remCount b else 0 := by
      rw [Finset.sum_congr rfl hS_bal, Finset.sum_comm]
      have hcomp := Equiv.sum_comp rev (fun b : A => if src (rev b) ∈ S then remCount b else 0)
      rw [← hcomp]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hrev]
      by_cases hmem : src a ∈ S
      · rw [if_pos hmem, Finset.sum_ite_eq S (src a), if_pos hmem]
      · rw [if_neg hmem, Finset.sum_ite_eq S (src a), if_neg hmem]
    have hsum_eq2 : ∑ v ∈ S, (k v - s'.odo v) =
        ∑ b : A, if src b ∈ S then remCount b else 0 := by
      have : ∀ w ∈ S, k w - s'.odo w = ∑ b : A, if src b = w then remCount b else 0 :=
        fun w _ => (hrem_sum_out w).symm
      rw [Finset.sum_congr rfl this, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hmem : src b ∈ S
      · rw [if_pos hmem, Finset.sum_ite_eq S (src b), if_pos hmem]
      · rw [if_neg hmem, Finset.sum_ite_eq S (src b), if_neg hmem]
    have hrem_zero_notS : ∀ b : A, src b ∉ S → remCount b = 0 := by
      intro b hb
      by_cases hbr : src b = root
      · simp [remCount, hbr, t.2.1]
      · have hge : ¬(s'.odo (src b) < k (src b)) := fun hlt =>
          hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr, hlt⟩)
        simp only [remCount]
        cases t.val (src b) with
        | none => rfl
        | some a₀ =>
          have hemp : Finset.Ico (s'.odo (src b)) (k (src b)) = ∅ :=
            Finset.Ico_eq_empty hge
          simp [hemp]
    have hzero_exit : ∑ b : A, (if src b ∈ S ∧ src (rev b) ∉ S then remCount b else 0) = 0 := by
      have hle_sum : (∑ b : A, if src b ∈ S then remCount b else 0) =
          (∑ b : A, if src (rev b) ∈ S then remCount b else 0) +
          (∑ b : A, if src b ∈ S ∧ src (rev b) ∉ S then remCount b else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases h1 : src b ∈ S <;> by_cases h2 : src (rev b) ∈ S
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2, hrem_zero_notS b h1]
        · simp [h1, h2]
      omega
    -- Pick v ∈ S minimizing distance to root in u
    let udist : V → ℕ := fun v => Nat.find (u.2.2.2 v)
    obtain ⟨v, hvS, hvmin⟩ := Finset.exists_min_image S udist hS_ne
    have hv_ne : v ≠ root := (Finset.mem_filter.mp hvS).2.1
    have hv_lt : s'.odo v < k v := (Finset.mem_filter.mp hvS).2.2
    rcases u.2.2.1 v hv_ne with ⟨b, hb, hbsrc⟩
    have hpar_notS : src (rev b) ∉ S := by
      intro hmem
      have hmin := hvmin (src (rev b)) hmem
      have hpos : 0 < udist v := by
        by_contra h0
        have h0' : udist v = 0 := by omega
        have := Nat.find_spec (u.2.2.2 v)
        rw [show Nat.find (u.2.2.2 v) = 0 from h0'] at this
        exact hv_ne this
      have hspec : (parent root src rev u.val)^[udist v] v = root := Nat.find_spec (u.2.2.2 v)
      have hpar_eq : parent root src rev u.val v = src (rev b) := by
        simp [parent, hb]
      have hreach : (parent root src rev u.val)^[udist v - 1] (src (rev b)) = root := by
        rw [← hpar_eq, ← Function.iterate_succ_apply, show (udist v - 1).succ = udist v by omega, hspec]
      have hle_d : udist (src (rev b)) ≤ udist v - 1 := Nat.find_min' (u.2.2.2 (src (rev b))) hreach
      omega
    have hrem_pos : 0 < remCount b := by
      rcases t.2.2.1 v hv_ne with ⟨a₀, ha₀, _⟩
      simp only [remCount, hbsrc, ha₀]
      refine Finset.card_pos.mpr ⟨k v - 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩⟩
      have hkv := hk_rot v hv_ne
      rw [ha₀, hb, Option.map_some, Option.some.injEq] at hkv
      rw [Nat.sub_add_cancel (by omega), hkv]
    have hterm_zero : (if src b ∈ S ∧ src (rev b) ∉ S then remCount b else 0) = 0 :=
      (Finset.sum_eq_zero_iff.mp hzero_exit) b (Finset.mem_univ b)
    simp only [hbsrc, hvS, hpar_notS, not_false_eq_true, and_self, ↓reduceIte] at hterm_zero
    omega
  have hnf' : NormalForm root s' := by
    intro v hv
    have hbv := hbal' v hv
    have hodo_fun : s'.odo = k := funext hodo_eq_k
    rw [hodo_fun] at hbv
    have hcv : c v + inCount src rev next t.val k v = k v := by
      simp only [c, hv, ↓reduceIte]
      exact Nat.sub_add_cancel (hin_le_k v hv)
    omega
  have hrot_u : s'.rot = u.val := by
    ext v
    by_cases hv : v = root
    · rw [hv]
      have h1 : s'.rot root = t.val root := by
        clear hnf' hodo_eq_k hbal' horoot' hrot' hzero' hle'
        suffices ∀ m (s₁ s₂ : FireState V A), FireSteps root src rev next m s₁ s₂ → s₂.rot root = s₁.rot root from
          this n' _ _ hsteps'
        intro m s₁ s₂ hst
        induction hst with
        | refl _ => rfl
        | step hs _ ih =>
          rw [ih]
          cases hs with
          | fire w _ hw _ _ => simp [fireAt, Function.update_of_ne (Ne.symm hw)]
      rw [h1, t.2.1, u.2.1]
    · rw [hrot' v hv, hodo_eq_k v, hk_rot v hv]
  rcases fireSteps_list root src rev next hsrc (listOfChips c) (fun _ => 0) (fun _ => 0) t with ⟨n1, o1, m1, hsteps1⟩
  have hc0 : (fun w => 0 + (listOfChips c).count w) = c := by ext w; simp [count_listOfChips]
  rw [hc0] at hsteps1
  have hnf1 : NormalForm root ⟨fun w => 0 + (if w = root then m1 else 0),
      ((listOfChips c).foldr (fun v acc => rotor root src rev next hsrc v acc) t).val, o1⟩ := by
    intro w hw; simp [hw]
  have heq := fireSteps_unique_normal hsteps1 hnf1 hsteps' hnf'
  have hrot_eq := congrArg FireState.rot heq
  rw [foldr_eq_actHom, hrot_u] at hrot_eq
  refine ⟨fun w => (c w : ℤ), Subtype.ext ?_⟩
  simpa [count_listOfChips] using hrot_eq

end ActionAndKernel

section Bicycles

variable {V A : Type*} [Fintype A] [DecidableEq V]

private lemma signedCut_eq_lap (src : A → V) (rev : A → A) (s : V → Bool) :
    signedCut src rev s = lap src rev (fun v => mark (s v)) := rfl

private lemma two_mul_halfCut (src : A → V) (rev : A → A) (s : V → Bool)
    (heven : ∀ v, Even (signedCut src rev s v)) :
    (fun v => 2 * halfCut src rev s v) = lap src rev (fun v => mark (s v)) := by
  ext v
  rcases heven v with ⟨k, hk⟩
  simp only [halfCut, signedCut_eq_lap]
  rw [show lap src rev (fun w => mark (s w)) v = k + k from hk]
  omega

private lemma mark_xor (a b : Bool) :
    mark (xor a b) = mark a + mark b - 2 * (mark a * mark b) := by
  cases a <;> cases b <;> rfl

end Bicycles

end OMA.P_mo_97282

theorem OMA.solution : type_of% @OMA.S_mo_97282.main := by
  intro V A _ _ _ root src rev next hrev hpair hconn hsrc hcyc
  classical
  refine ⟨OMA.P_mo_97282.actHom root src rev next hsrc, ?_, ?_, ?_, ?_, ?_⟩
  · -- Condition 1: single chip routing
    intro v t
    rcases OMA.P_mo_97282.rotor_spec root src rev next hsrc v t with ⟨n, hn, _⟩
    refine ⟨n, ?_⟩
    rw [OMA.P_mo_97282.actHom_unit]
    exact hn
  · -- Condition 2: transitivity
    intro t u
    exact OMA.P_mo_97282.actHom_transitive root src rev next hrev hconn hsrc hcyc t u
  · -- Condition 3: 2-torsion characterized by bicycles
    intro d
    constructor
    · intro h2
      rcases OMA.P_mo_97282.nonempty_trees root src rev hrev hconn with ⟨t₀⟩
      have hfix : OMA.P_mo_97282.actHom root src rev next hsrc (Multiplicative.ofAdd (d + d)) t₀ = t₀ := by
        rw [h2]; rfl
      rcases OMA.P_mo_97282.actHom_eq_self_imp_lap root src rev next hrev hconn hsrc hcyc (d + d) t₀ hfix with
        ⟨q, hq_root, hq_eq⟩
      let s : V → Bool := fun v => decide (q v % 2 ≠ 0)
      let p : V → ℤ := fun v => q v / 2
      have hq_decomp : q = (fun v => 2 * p v) + (fun v => mark (s v)) := by
        ext v
        simp only [Pi.add_apply, p, s, mark]
        by_cases h0 : q v % 2 = 0
        · simp [h0]; omega
        · simp [h0]; omega
      have hlap_even : ∀ v, Even (signedCut src rev s v) := by
        have hlap_q_even : ∀ v, Even (OMA.P_mo_97282.lap src rev q v) := by
          intro v
          by_cases hv : v = root
          · rw [hv]
            have hsum := OMA.P_mo_97282.sum_lap src rev q
            have hsum_er : OMA.P_mo_97282.lap src rev q root =
                -(∑ w ∈ Finset.univ.erase root, OMA.P_mo_97282.lap src rev q w) := by
              have h1 := Finset.add_sum_erase Finset.univ (OMA.P_mo_97282.lap src rev q) (Finset.mem_univ root)
              omega
            rw [hsum_er]
            have hsum_d : ∑ w ∈ Finset.univ.erase root, OMA.P_mo_97282.lap src rev q w =
                2 * ∑ w ∈ Finset.univ.erase root, d w := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun w hw => ?_
              have hne := (Finset.mem_erase.mp hw).1
              have hdw := hq_eq w hne
              simp only [Pi.add_apply] at hdw
              omega
            rw [hsum_d]
            exact ⟨-(∑ w ∈ Finset.univ.erase root, d w), by ring⟩
          · have hdv := hq_eq v hv
            simp only [Pi.add_apply] at hdv
            exact ⟨d v, by omega⟩
        intro v
        have h1 := hlap_q_even v
        have h2 : OMA.P_mo_97282.lap src rev q v =
            2 * OMA.P_mo_97282.lap src rev p v + signedCut src rev s v := by
          rw [hq_decomp, OMA.P_mo_97282.lap_add, Pi.add_apply, OMA.P_mo_97282.lap_smul]
          rfl
        rcases h1 with ⟨k, hk⟩
        exact ⟨k - OMA.P_mo_97282.lap src rev p v, by omega⟩
      have hbike : Bike root src rev s := ⟨by simp [s, hq_root], hlap_even⟩
      refine ⟨s, hbike, ?_⟩
      have hdiff : ∀ v, v ≠ root → d v = halfCut src rev s v + OMA.P_mo_97282.lap src rev p v := by
        intro v hv
        have hdv := hq_eq v hv
        simp only [Pi.add_apply] at hdv
        have h2 : OMA.P_mo_97282.lap src rev q v =
            2 * OMA.P_mo_97282.lap src rev p v + 2 * halfCut src rev s v := by
          rw [hq_decomp, OMA.P_mo_97282.lap_add, Pi.add_apply, OMA.P_mo_97282.lap_smul,
            ← OMA.P_mo_97282.two_mul_halfCut src rev s hlap_even]
        omega
      have h1 : OMA.P_mo_97282.actHom root src rev next hsrc (Multiplicative.ofAdd d) =
          OMA.P_mo_97282.actHom root src rev next hsrc
            (Multiplicative.ofAdd (halfCut src rev s + OMA.P_mo_97282.lap src rev p)) :=
        OMA.P_mo_97282.actHom_root_indep root src rev next hsrc _ _ hdiff
      rw [h1, ofAdd_add, map_mul, OMA.P_mo_97282.actHom_lap root src rev next hrev hsrc hcyc, mul_one]
    · rintro ⟨s, hbike, hact⟩
      rw [ofAdd_add, map_mul, hact, ← map_mul, ← ofAdd_add]
      have h2 : halfCut src rev s + halfCut src rev s = OMA.P_mo_97282.lap src rev (fun v => mark (s v)) := by
        rw [← OMA.P_mo_97282.two_mul_halfCut src rev s hbike.2]
        ext v; simp [Pi.add_apply]; ring
      rw [h2]
      exact OMA.P_mo_97282.actHom_lap root src rev next hrev hsrc hcyc _
  · -- Condition 4: freeness of bicycle action
    intro s hbike t
    constructor
    · intro hfix
      rcases OMA.P_mo_97282.actHom_eq_self_imp_lap root src rev next hrev hconn hsrc hcyc
          (halfCut src rev s) t hfix with ⟨q, hq_root, hq_eq⟩
      have h2eq : ∀ v, v ≠ root →
          OMA.P_mo_97282.lap src rev (fun w => mark (s w) - 2 * q w) v = 0 := by
        intro v hv
        change OMA.P_mo_97282.lap src rev ((fun w => mark (s w)) - (fun w => 2 * q w)) v = 0
        rw [OMA.P_mo_97282.lap_sub, Pi.sub_apply, OMA.P_mo_97282.lap_smul,
          ← OMA.P_mo_97282.two_mul_halfCut src rev s hbike.2]
        dsimp only
        rw [hq_eq v hv]
        ring
      have h2all : OMA.P_mo_97282.lap src rev (fun w => mark (s w) - 2 * q w) = 0 := by
        ext v
        simp only [Pi.zero_apply]
        by_cases hv : v = root
        · rw [hv]
          have hsum := OMA.P_mo_97282.sum_lap src rev (fun w => mark (s w) - 2 * q w)
          have h1 := Finset.add_sum_erase Finset.univ
            (OMA.P_mo_97282.lap src rev (fun w => mark (s w) - 2 * q w)) (Finset.mem_univ root)
          have h0 : ∑ w ∈ Finset.univ.erase root,
              OMA.P_mo_97282.lap src rev (fun x => mark (s x) - 2 * q x) w = 0 :=
            Finset.sum_eq_zero fun w hw => h2eq w (Finset.mem_erase.mp hw).1
          linarith [hsum, h1, h0]
        · exact h2eq v hv
      have hconst := OMA.P_mo_97282.lap_eq_zero_const root src rev hrev hconn _ h2all
      intro v
      have hv := hconst v
      rw [hbike.1, hq_root] at hv
      simp only [mark, Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero] at hv
      cases hsv : s v
      · rfl
      · simp only [hsv, ↓reduceIte] at hv
        omega
    · intro hs
      have hzero : halfCut src rev s = 0 := by
        ext v
        simp [halfCut, signedCut, hs, mark]
      rw [hzero, ofAdd_zero, map_one]
      rfl
  · -- Condition 5: XOR acts as composition
    intro s u hbikes hbikeu
    let w : V → ℤ := fun v => mark (s v) * mark (u v)
    have hdecomp : (fun v => mark (xor (s v) (u v))) =
        (fun v => mark (s v)) + (fun v => mark (u v)) - (fun v => 2 * w v) := by
      ext v
      simp only [Pi.sub_apply, Pi.add_apply, w]
      exact OMA.P_mo_97282.mark_xor (s v) (u v)
    have hlap_xor : signedCut src rev (fun v => xor (s v) (u v)) =
        signedCut src rev s + signedCut src rev u - (fun v => 2 * OMA.P_mo_97282.lap src rev w v) := by
      rw [OMA.P_mo_97282.signedCut_eq_lap, hdecomp, OMA.P_mo_97282.lap_sub, OMA.P_mo_97282.lap_add,
        OMA.P_mo_97282.lap_smul]
      rfl
    have hbike_xor : Bike root src rev (fun v => xor (s v) (u v)) := by
      refine ⟨by simp [hbikes.1, hbikeu.1], fun v => ?_⟩
      rcases hbikes.2 v with ⟨a, ha⟩
      rcases hbikeu.2 v with ⟨b, hb⟩
      have hv := congrFun hlap_xor v
      simp only [Pi.sub_apply, Pi.add_apply] at hv
      exact ⟨a + b - OMA.P_mo_97282.lap src rev w v, by omega⟩
    refine ⟨hbike_xor, ?_⟩
    have hhalf_eq : halfCut src rev (fun v => xor (s v) (u v)) =
        halfCut src rev s + halfCut src rev u - OMA.P_mo_97282.lap src rev w := by
      ext v
      have h1 := congrFun (OMA.P_mo_97282.two_mul_halfCut src rev _ hbike_xor.2) v
      have h2 := congrFun (OMA.P_mo_97282.two_mul_halfCut src rev s hbikes.2) v
      have h3 := congrFun (OMA.P_mo_97282.two_mul_halfCut src rev u hbikeu.2) v
      have h4 := congrFun hlap_xor v
      simp only [Pi.sub_apply, Pi.add_apply] at h4 ⊢
      change 2 * halfCut src rev (fun v => xor (s v) (u v)) v = signedCut src rev (fun v => xor (s v) (u v)) v at h1
      change 2 * halfCut src rev s v = signedCut src rev s v at h2
      change 2 * halfCut src rev u v = signedCut src rev u v at h3
      omega
    rw [hhalf_eq, sub_eq_add_neg, ofAdd_add, ofAdd_add, ofAdd_neg, map_mul, map_mul, map_inv,
      OMA.P_mo_97282.actHom_lap root src rev next hrev hsrc hcyc, inv_one, mul_one]
