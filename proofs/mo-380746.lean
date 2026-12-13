import OMAStatements.S_mo_380746

open Matrix Set
open scoped Pointwise
open OMA.S_mo_380746
namespace OMA.AffCounter

abbrev GL3 := Matrix.GeneralLinearGroup (Fin 3) ℚ

def ma : GL3 where
  val := !![2,1,1;1,0,0;0,0,1]
  inv := !![0,1,0;1,-2,-1;0,0,1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ]

def mb : GL3 where
  val := !![0,1,0;1,2,0;0,0,1]
  inv := !![-2,1,0;1,0,0;0,0,1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ]

def grp : Subgroup GL3 := Subgroup.closure {ma, mb}

lemma fg : grp.FG := by
  classical
  refine ⟨{ma, mb}, ?_⟩
  simp [grp]

def mat (i : Fin 4) : GL3 := ![ma,mb,ma⁻¹,mb⁻¹] i

lemma mat_mem (i : Fin 4) : mat i ∈ grp := by
  have ha : ma ∈ grp := Subgroup.subset_closure (by simp)
  have hb : mb ∈ grp := Subgroup.subset_closure (by simp)
  fin_cases i <;> simp [mat, ha, hb, grp.inv_mem]

def elem (i : Fin 4) : grp := ⟨mat i, mat_mem i⟩

noncomputable local instance : MulAction grp (Fin 3 → ℝ) := realAction grp

lemma gen {p : grp → Prop} (ho : p 1)
    (hm : ∀ (i : Fin 4) (y : grp), p y → p (elem i * y)) (g : grp) : p g := by
  refine Subgroup.closure_induction_left (p := fun x hx => p ⟨x,hx⟩) ho ?_ ?_ g.property
  · intro x hx y hy hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hm 0 ⟨y,hy⟩ hp
    · exact hm 1 ⟨y,hy⟩ hp
  · intro x hx y hy hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hm 2 ⟨y,hy⟩ hp
    · exact hm 3 ⟨y,hy⟩ hp

lemma act_closed (P : (Fin 3 → ℝ) → Prop) (hs : ∀ i x, P x → P (elem i • x))
    (g : grp) {x : Fin 3 → ℝ} (hx : P x) : P (g • x) := by
  induction g using gen with
  | ho => simpa using hx
  | hm i g ih => rw [mul_smul]; exact hs i _ ih

lemma mat_int (i : Fin 4) (j k : Fin 3) : ∃ z : ℤ, (mat i).val j k = (z : ℚ) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨-1, rfl⟩ | exact ⟨-2, rfl⟩

lemma integral (g : grp) (j k : Fin 3) : ∃ z : ℤ, g.val.val j k = (z : ℚ) := by
  revert j k
  induction g using gen with
  | ho =>
    intro j k
    by_cases h : j = k
    · subst k; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [h]⟩
  | hm i g ih =>
    intro j k
    choose u hu using mat_int i j
    choose v hv using fun l => ih l k
    refine ⟨∑ l, u l * v l, ?_⟩
    change ((mat i).val * g.val.val) j k = _
    simp [Matrix.mul_apply, hu, hv]

def vec {R : Type} (a b c : R) : Fin 3 → R := ![a,b,c]

def step {R : Type} [Ring R] (a b : R) (i : Fin 4) (p : R × R) : R × R :=
  ![(2*p.1+p.2+a,p.1),(p.2,p.1+2*p.2+b),
    (p.2,p.1-2*p.2-a),(p.2-2*p.1-b,p.1)] i

lemma smul_vec (i : Fin 4) (x y z : ℝ) :
    elem i • vec x y z = vec (step z 0 i (x,y)).1 (step z 0 i (x,y)).2 z := by
  ext j
  change (((algebraMap ℚ ℝ).mapMatrix (mat i).val).mulVec (vec x y z)) j = _
  fin_cases i <;> fin_cases j <;>
    norm_num [mat, ma, mb, vec, step, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      RingHom.mapMatrix_apply, Matrix.map_apply, Units.inv_mk] <;> ring

def plane : Set (Fin 3 → ℝ) := {x | x 2 = 1}

def lat : AddSubgroup (Fin 3 → ℤ) where
  carrier := {x | x 2 = 0}
  zero_mem' := rfl
  add_mem' := by intros x y hx hy; change x 2 + y 2 = 0; rw [hx, hy, add_zero]
  neg_mem' := by intros x hx; change -x 2 = 0; rw [hx, neg_zero]

lemma eta_vec {R : Type} (p : Fin 3 → R) : vec (p 0) (p 1) (p 2) = p := by
  ext i; fin_cases i <;> rfl

lemma inv_plane (x : Fin 3 → ℝ) (hx : x ∈ plane) (g : grp) : g • x ∈ plane := by
  induction g using gen with
  | ho => simpa using hx
  | hm i g ih =>
    rw [mul_smul, ← eta_vec (g • x), smul_vec]
    exact ih

lemma plane_eq : plane = intToReal (vec 0 0 1) +ᵥ
    (Submodule.span ℝ (intToReal '' (lat : Set (Fin 3 → ℤ))) : Set (Fin 3 → ℝ)) := by
  ext x
  rw [Set.mem_vadd_set]
  constructor
  · intro hx
    refine ⟨vec (x 0) (x 1) 0, ?_, ?_⟩
    · have hz (u : Fin 3 → ℤ) (hu : u ∈ lat) : intToReal u ∈ Submodule.span ℝ
          (intToReal '' (lat : Set (Fin 3 → ℤ))) := Submodule.subset_span ⟨u,hu,rfl⟩
      have hmem := (Submodule.span ℝ (intToReal '' (lat : Set (Fin 3 → ℤ)))).add_mem
        ((Submodule.span ℝ _).smul_mem (x 0) (hz (vec 1 0 0) rfl))
        ((Submodule.span ℝ _).smul_mem (x 1) (hz (vec 0 1 0) rfl))
      have heq : vec (x 0) (x 1) 0 =
          x 0 • intToReal (vec 1 0 0) + x 1 • intToReal (vec 0 1 0) := by
        ext i
        fin_cases i <;> simp [vec, intToReal]
      rw [heq]
      exact hmem
    · change intToReal (vec 0 0 1) + vec (x 0) (x 1) 0 = x
      ext i
      fin_cases i <;> simp [vec, intToReal, show x 2 = 1 from hx]
  · rintro ⟨v,hv,rfl⟩
    change (intToReal (vec 0 0 1) + v) 2 = 1
    suffices v 2 = 0 by simp [intToReal, vec, this]
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨u,hu,rfl⟩ := hv
      simp [intToReal, show u 2 = 0 from hu]
    | zero => rfl
    | add v w hv hw h₁ h₂ => simpa using congrArg₂ (· + ·) h₁ h₂
    | smul r v hv h => simp [h]

def opp (i : Fin 4) : Fin 4 := ![2,3,0,1] i

lemma step_opp {R : Type} [CommRing R] (a b : R) (i : Fin 4) (p : R × R) :
    step a b (opp i) (step a b i p) = p := by
  rcases p with ⟨x,y⟩
  fin_cases i <;> simp [step, opp] <;> ring

def sz (p : ℤ × ℤ) : ℕ := (|p.1| + |p.2|).toNat

lemma desc (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) :
    sz (step 1 0 0 (x,y)) < sz (x,y) ∨
    sz (step 1 0 1 (x,y)) < sz (x,y) ∨
    sz (step 1 0 2 (x,y)) < sz (x,y) ∨
    sz (step 1 0 3 (x,y)) < sz (x,y) ∨
    sz (step 1 0 0 (step 1 0 3 (x,y))) < sz (x,y) ∨
    sz (step 1 0 2 (step 1 0 1 (x,y))) < sz (x,y) := by
  simp [sz, step, abs_eq_max_neg]
  omega

lemma orbit_aux (P : ℤ × ℤ → Prop) (h0 : P (0,0))
    (hs : ∀ i p, P p → P (step 1 0 i p)) (p : ℤ × ℤ) : P p := by
  have back (i : Fin 4) (p : ℤ × ℤ) (h : P (step 1 0 i p)) : P p := by
    simpa only [step_opp] using hs (opp i) _ h
  have axis (x : ℤ) : P (x,0) := by
    induction x using Int.induction_on with
    | zero => exact h0
    | succ n ih => simpa [step] using hs 0 _ (hs 1 (↑n,0) ih)
    | pred n ih => simpa [step] using hs 3 _ (hs 2 (-↑n,0) ih)
  induction p using (measure sz).wf.induction with
  | h p ih =>
    rcases p with ⟨x,y⟩
    by_cases hy : y = 0
    · subst y; exact axis x
    by_cases hx : x = 0
    · subst x; simpa [step] using hs 1 _ (axis y)
    rcases desc x y hx hy with h | h | h | h | h | h
    · exact back 0 _ (ih _ h)
    · exact back 1 _ (ih _ h)
    · exact back 2 _ (ih _ h)
    · exact back 3 _ (ih _ h)
    · exact back 3 _ (back 0 _ (ih _ h))
    · exact back 1 _ (back 2 _ (ih _ h))

noncomputable def embed (s c : ℝ) (p : ℤ × ℤ) : Fin 3 → ℝ :=
  vec (s * p.1 + c) (s * p.2 + c) 1

lemma smul_org (i : Fin 4) (p : ℤ × ℤ) :
    elem i • embed 1 0 p = embed 1 0 (step 1 0 i p) := by
  unfold embed
  rw [smul_vec]
  rcases p with ⟨x,y⟩
  ext j
  fin_cases i <;> fin_cases j <;> simp [step, vec]

lemma smul_scaled (i : Fin 4) (p : ℤ × ℤ) :
    elem i • embed (1/2) (-1/4) p = embed (1/2) (-1/4) (step 1 (-1) i p) := by
  unfold embed
  rw [smul_vec]
  rcases p with ⟨x,y⟩
  ext j
  fin_cases i <;> fin_cases j <;> simp [step, vec] <;> ring

lemma trans_eq : intToReal (vec 0 0 1) +ᵥ (intToReal '' (lat : Set (Fin 3 → ℤ))) =
    Set.range (embed 1 0) := by
  ext x
  rw [Set.mem_vadd_set]
  constructor
  · rintro ⟨v,⟨u,hu,rfl⟩,rfl⟩
    refine ⟨(u 0,u 1),?_⟩
    change _ = intToReal (vec 0 0 1) + intToReal u
    ext i
    fin_cases i <;> simp [embed, vec, intToReal, show u 2 = 0 from hu]
  · rintro ⟨⟨x,y⟩,rfl⟩
    refine ⟨intToReal (vec x y 0), ⟨vec x y 0,rfl,rfl⟩,?_⟩
    change intToReal (vec 0 0 1) + intToReal (vec x y 0) = _
    ext i
    fin_cases i <;> simp [embed, vec, intToReal]

lemma int_orbit : MulAction.orbit grp (intToReal (vec 0 0 1)) =
    intToReal (vec 0 0 1) +ᵥ (intToReal '' (lat : Set (Fin 3 → ℤ))) := by
  rw [trans_eq]
  have h0 : intToReal (vec 0 0 1) = embed 1 0 (0,0) := by
    ext i; fin_cases i <;> simp [embed, vec, intToReal]
  rw [h0]
  ext x
  constructor
  · rintro ⟨g,rfl⟩
    apply act_closed (fun y => y ∈ Set.range (embed 1 0)) _ g ⟨(0,0),rfl⟩
    rintro i _ ⟨p,rfl⟩
    rw [smul_org]
    exact ⟨_,rfl⟩
  · rintro ⟨p,rfl⟩
    apply orbit_aux (fun q => embed 1 0 q ∈ MulAction.orbit grp (embed 1 0 (0,0))) _ _ p
    · exact ⟨1, one_smul _ _⟩
    · rintro i q ⟨g,hg⟩
      refine ⟨elem i * g, ?_⟩
      change g • embed 1 0 (0,0) = embed 1 0 q at hg
      change (elem i * g) • embed 1 0 (0,0) = _
      rw [mul_smul, hg, smul_org]

def zone (t : ℤ) (i : Fin 4) (p : ℤ × ℤ) : Prop :=
  let (x,y) := p
  ![(t-1 ≤ x ∧ t-1 ≤ y ∧ 0 < x-y-1) ∨ (x ≤ 1-t ∧ y ≤ 1-t ∧ x-y-1 < 0),
    (t-1 ≤ x ∧ t-1 ≤ y ∧ x-y-1 < 0) ∨ (x ≤ 1-t ∧ y ≤ 1-t ∧ 0 < x-y-1),
    (x ≤ 1-t ∧ t-1 ≤ y ∧ 0 < x+y) ∨ (t-1 ≤ x ∧ y ≤ 1-t ∧ x+y < 0),
    (t-1 ≤ x ∧ y ≤ 1-t ∧ 0 < x+y) ∨ (x ≤ 1-t ∧ t-1 ≤ y ∧ x+y < 0)] i

lemma zone_step {t : ℤ} (ht : 3 ≤ t) {i j : Fin 4} {p : ℤ × ℤ} (h : zone t j p)
    (hne : i ≠ opp j) : zone t i (step 1 (-1) i p) := by
  rcases p with ⟨x,y⟩
  fin_cases i <;> fin_cases j <;> simp [opp, zone, step] at * <;> omega

inductive Good (t : ℤ) : Option (Fin 4) → ℤ × ℤ → Prop
  | horiz : Good t none (t,0)
  | vert : Good t none (0,t-1)
  | next {j i p} : Good t j p → zone t i (step 1 (-1) i p) → Good t (some i) (step 1 (-1) i p)

lemma good_step {t : ℤ} (ht : 3 ≤ t) (i : Fin 4) {j : Option (Fin 4)} {p : ℤ × ℤ}
    (h : Good t j p) : ∃ k, Good t k (step 1 (-1) i p) := by
  cases h with
  | horiz =>
    fin_cases i
    · exact ⟨_, Good.next Good.horiz (by simp [zone, step]; omega)⟩
    · exact ⟨none, by simpa [step, sub_eq_add_neg] using (Good.vert (t := t))⟩
    · exact ⟨none, by simpa [step] using (Good.vert (t := t))⟩
    · exact ⟨_, Good.next Good.horiz (by simp [zone, step]; omega)⟩
  | vert =>
    fin_cases i
    · exact ⟨none, by simpa [step] using (Good.horiz (t := t))⟩
    · exact ⟨_, Good.next Good.vert (by simp [zone, step]; omega)⟩
    · exact ⟨_, Good.next Good.vert (by simp [zone, step]; omega)⟩
    · exact ⟨none, by simpa [step] using (Good.horiz (t := t))⟩
  | @next j k p h hz =>
    by_cases hk : i = opp k
    · subst i
      rw [step_opp]
      exact ⟨_, h⟩
    · exact ⟨_, Good.next (.next h hz) (zone_step ht hz hk)⟩

lemma good_big {t : ℤ} {j : Option (Fin 4)} {p : ℤ × ℤ} (h : Good t j p) :
    t-1 ≤ p.1 ∨ p.1 ≤ 1-t ∨ t-1 ≤ p.2 := by
  cases h with
  | horiz => simp
  | vert => simp
  | @next j i p h hz =>
    generalize hq : step 1 (-1) i p = q at hz ⊢
    rcases q with ⟨x,y⟩
    fin_cases i <;> simp [zone] at hz ⊢ <;> omega

lemma far_orbit {t : ℤ} (ht : 3 ≤ t) (g : grp) :
    ∃ j p, Good t j p ∧ g • embed (1/2) (-1/4) (t,0) = embed (1/2) (-1/4) p := by
  apply act_closed (fun x => ∃ j p, Good t j p ∧ x = embed (1/2) (-1/4) p) _ g
  · exact ⟨none,_,Good.horiz,rfl⟩
  · rintro i _ ⟨j,p,h,rfl⟩
    obtain ⟨k,hk⟩ := good_step ht i h
    exact ⟨k,_,hk,smul_scaled i p⟩

lemma not_cover (P : Set (Fin 3 → ℝ)) (hb : Bornology.IsBounded P) :
    (⋃ g : grp, g • P) ≠ plane := by
  intro heq
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp hb
  obtain ⟨t,ht⟩ := exists_int_gt (2 * |C| + 4)
  have ht' : 3 ≤ t := by
    have h : (3 : ℝ) ≤ (t : ℝ) := by linarith [abs_nonneg C]
    exact_mod_cast h
  have hx : embed (1/2) (-1/4) (t,0) ∈ plane := rfl
  rw [← heq] at hx
  obtain ⟨g,hx⟩ := Set.mem_iUnion.mp hx
  obtain ⟨p,hp,hp'⟩ := hx
  obtain ⟨j,q,hq,hq'⟩ := far_orbit ht' g⁻¹
  have hpq : p = embed (1/2) (-1/4) q := by
    rw [← hq', ← hp', inv_smul_smul]
  have bound (i : Fin 3) : |p i| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm p i).trans (hC p hp)
  have b0 := abs_le.mp (bound 0)
  have b1 := abs_le.mp (bound 1)
  rw [hpq] at b0 b1
  simp [embed, vec] at b0 b1
  have hC' : C ≤ |C| := le_abs_self C
  rcases good_big hq with hh | hh | hh
  · have h : (t : ℝ) - 1 ≤ (q.1 : ℝ) := by exact_mod_cast hh
    linarith
  · have h : (q.1 : ℝ) ≤ 1 - (t : ℝ) := by exact_mod_cast hh
    linarith
  · have h : (t : ℝ) - 1 ≤ (q.2 : ℝ) := by exact_mod_cast hh
    linarith

end OMA.AffCounter

open OMA.AffCounter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380746.main) := by
  intro h
  obtain ⟨P,_,hb,hcover⟩ := h 3 grp fg integral lat (vec 0 0 1) plane plane_eq inv_plane int_orbit
  exact not_cover P hb hcover
