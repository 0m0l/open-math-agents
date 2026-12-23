import OMAStatements.S_mo_356093
import Mathlib

namespace OMA.Aux356093

open OMA.S_mo_356093 Finset Filter
open scoped BigOperators Topology

variable {n m : ℕ}

private theorem extend {E : Fin m → Fin n × Fin n} {S T : Finset (Fin m)}
    (h : S ⊆ T) {x y} (p : ConnectedBy E S x y) : ConnectedBy E T x y :=
  Relation.ReflTransGen.mono (fun _ _ ⟨e,he,hh⟩ => ⟨e,h he,hh⟩) _ _ p

private theorem symm_path {E : Fin m → Fin n × Fin n} {S : Finset (Fin m)}
    {x y} (p : ConnectedBy E S x y) : ConnectedBy E S y x := by
  induction p with
  | refl => exact .refl
  | tail h hstep ih =>
    obtain ⟨e,he,hh⟩ := hstep
    exact (Relation.ReflTransGen.single ⟨e,he,hh.symm⟩).trans ih

private theorem redundant {E : Fin m → Fin n × Fin n} {S : Finset (Fin m)} {e : Fin m}
    (h : ConnectedBy E S (E e).1 (E e).2) {a b} :
    ConnectedBy E (insert e S) a b ↔ ConnectedBy E S a b := by
  refine ⟨fun p => ?_,extend (subset_insert _ _)⟩
  apply Relation.reflTransGen_closed _ _ _ p
  rintro x y ⟨j,hj,he⟩
  change ConnectedBy E S x y
  rcases mem_insert.mp hj with rfl | hj
  · rcases he with he | he
    · simpa only [he] using h
    · simpa only [he] using symm_path h
  · exact .single ⟨j,hj,he⟩

private noncomputable def roots (E : Fin m → Fin n × Fin n) (P : Finset (Fin m)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => ∀ w, ConnectedBy E P v w → v ≤ w)

private theorem in_roots {E : Fin m → Fin n × Fin n} {P : Finset (Fin m)} {v} :
    v ∈ roots E P ↔ ∀ w, ConnectedBy E P v w → v ≤ w := by
  classical
  simp [roots]

private theorem has_root (E : Fin m → Fin n × Fin n) (P : Finset (Fin m)) (v : Fin n) :
    ∃ w ∈ roots E P, ConnectedBy E P v w := by
  classical
  let c := Finset.univ.filter fun x => ConnectedBy E P v x
  have mem (x) : x ∈ c ↔ ConnectedBy E P v x := by simp [c]
  have hn : c.Nonempty := ⟨v,(mem v).mpr .refl⟩
  have h := (mem _).mp (min'_mem c hn)
  refine ⟨c.min' hn, in_roots.mpr fun w hw => ?_,h⟩
  exact min'_le _ _ ((mem w).mpr (h.trans hw))

private theorem root_sub (E : Fin m → Fin n × Fin n) (P : Finset (Fin m)) (e : Fin m) :
    roots E (insert e P) ⊆ roots E P := by
  intro v hv
  exact in_roots.mpr fun w hw => in_roots.mp hv w (extend (subset_insert ..) hw)

private theorem loses_root (E : Fin m → Fin n × Fin n) (P : Finset (Fin m)) (e : Fin m)
    (h : ¬ ConnectedBy E P (E e).1 (E e).2) :
    (roots E (insert e P)).card < (roots E P).card := by
  apply card_lt_card
  refine (root_sub E P e).ssubset_of_ne ?_
  intro he
  obtain ⟨x,hx,px⟩ := has_root E P (E e).1
  obtain ⟨y,hy,py⟩ := has_root E P (E e).2
  have edge : ConnectedBy E (insert e P) (E e).1 (E e).2 :=
    .single ⟨e,mem_insert_self ..,Or.inl (by simp)⟩
  have path := ((extend (subset_insert e P) (symm_path px)).trans edge).trans
    (extend (subset_insert e P) py)
  rw [← he] at hx hy
  have eq := le_antisymm (in_roots.mp hx y path) (in_roots.mp hy x (symm_path path))
  subst y
  exact h (px.trans (symm_path py))

private noncomputable def avg (R : Finset (Fin m)) (F : Finset (Fin m) → ℝ) : ℝ :=
  (∑ S ∈ R.powerset, F S) / (2:ℝ)^R.card

private noncomputable def delta (R : Finset (Fin m)) (F : Finset (Fin m) → ℝ) : ℝ :=
  avg R (fun S => ∑ j ∈ S, (F S - F (S.erase j)))

private theorem avg_add (R : Finset (Fin m)) (F G : Finset (Fin m) → ℝ) :
    avg R (fun S => F S + G S) = avg R F + avg R G := by
  simp [avg,Finset.sum_add_distrib,add_div]

private theorem avg_sub (R : Finset (Fin m)) (F G : Finset (Fin m) → ℝ) :
    avg R (fun S => F S - G S) = avg R F - avg R G := by
  simp [avg,Finset.sum_sub_distrib,sub_div]

private theorem avg_congr (R : Finset (Fin m)) {F G : Finset (Fin m) → ℝ}
    (h : ∀ S ⊆ R, F S = G S) : avg R F = avg R G := by
  unfold avg
  rw [Finset.sum_congr rfl (fun S hS => h S (mem_powerset.mp hS))]

private theorem avg_split {R : Finset (Fin m)} {e : Fin m} (he : e ∉ R)
    (F : Finset (Fin m) → ℝ) :
    avg (insert e R) F = (avg R F + avg R (fun S => F (insert e S)))/2 := by
  unfold avg
  rw [sum_powerset_insert he,card_insert_of_notMem he,pow_succ]
  ring

private theorem delta_split {R : Finset (Fin m)} {e : Fin m} (he : e ∉ R)
    (F : Finset (Fin m) → ℝ) :
    delta (insert e R) F =
      (delta R F + delta R (fun S => F (insert e S)) +
        (avg R (fun S => F (insert e S)) - avg R F))/2 := by
  unfold delta
  rw [avg_split he]
  have eq : avg R (fun S => ∑ j ∈ insert e S, (F (insert e S) - F ((insert e S).erase j))) =
      avg R (fun S => (F (insert e S) - F S) +
        ∑ j ∈ S, (F (insert e S) - F (insert e (S.erase j)))) := by
    apply avg_congr
    intro S hS
    have hn : e ∉ S := fun h => he (hS h)
    rw [sum_insert hn,erase_insert hn]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [erase_insert_of_ne (by rintro rfl; exact hn hj : e ≠ j)]
  rw [eq,avg_add,avg_sub]
  ring

private noncomputable def flag (E : Fin m → Fin n × Fin n) (a b : Fin n) (P S : Finset (Fin m)) : ℝ := by
  classical
  exact if ConnectedBy E (P ∪ S) a b then 1 else 0

private theorem flag_insert (E : Fin m → Fin n × Fin n) (a b : Fin n)
    (P : Finset (Fin m)) (e : Fin m) :
    (fun S => flag E a b P (insert e S)) = flag E a b (insert e P) := by
  funext S
  have he : P ∪ insert e S = insert e P ∪ S := by ext; simp
  have hp := congrArg (fun Q => ConnectedBy E Q a b) he
  unfold flag
  split_ifs <;> first | rfl | exfalso; tauto

private theorem flag_redundant (E : Fin m → Fin n × Fin n) (a b : Fin n)
    (P : Finset (Fin m)) (e : Fin m) (h : ConnectedBy E P (E e).1 (E e).2) :
    flag E a b (insert e P) = flag E a b P := by
  funext S
  simp only [flag,insert_union]
  have hh := redundant (a:=a) (b:=b) (extend (subset_union_left (s₂:=S)) h)
  by_cases hc : ConnectedBy E (P ∪ S) a b
  · simp [hc,hh.mpr hc]
  · simp [hc,mt hh.mp hc]

private theorem quadratic (E : Fin m → Fin n × Fin n) (a b : Fin n)
    (R P : Finset (Fin m)) (z : ℝ) :
    2*z*delta R (flag E a b P) ≤
      2*((roots E P).card:ℝ)*z^2 + avg R (flag E a b P)*(1-avg R (flag E a b P)) := by
  classical
  induction R using Finset.induction_on generalizing P with
  | empty =>
    have empty_avg (F : Finset (Fin m) → ℝ) : avg ∅ F = F ∅ := by simp [avg]
    simp only [delta,empty_avg,sum_empty, mul_zero]
    unfold flag
    split_ifs <;> nlinarith [sq_nonneg z,mul_nonneg (Nat.cast_nonneg (roots E P).card (α:=ℝ)) (sq_nonneg z)]
  | @insert e R he ih =>
    rw [delta_split he,avg_split he,flag_insert]
    have h₀ := ih P
    have h₁ := ih (insert e P)
    by_cases hc : ConnectedBy E P (E e).1 (E e).2
    · rw [flag_redundant E a b P e hc]
      linarith
    · have hl : ((roots E (insert e P)).card:ℝ)+1 ≤ (roots E P).card := by
        exact_mod_cast loses_root E P e hc
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg z),
        sq_nonneg (z - (avg R (flag E a b (insert e P)) - avg R (flag E a b P))/2)]

private theorem bridge_as_delta (E : Fin m → Fin n × Fin n) (a b : Fin n) :
    expectedBridgeCount E a b = delta univ (flag E a b ∅) := by
  classical
  unfold expectedBridgeCount delta avg
  simp only [card_univ,Fintype.card_fin]
  congr 1
  apply Finset.sum_congr rfl
  intro S hS
  unfold bridgeCount
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [flag, empty_union]
  by_cases hs : ConnectedBy E S a b
  · by_cases h₀ : ConnectedBy E (S.erase j) a b <;> simp [hs,h₀]
  · have h₀ : ¬ ConnectedBy E (S.erase j) a b := mt (extend (erase_subset j S)) hs
    simp [hs,h₀]

theorem root_bound (E : Fin m → Fin n × Fin n) (a b : Fin n) :
    expectedBridgeCount E a b ≤ 2*Real.sqrt n := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) a.isLt
  have hroot : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hsq := Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)
  let z := (Real.sqrt n)⁻¹
  have hz : (Real.sqrt n)*z = 1 := mul_inv_cancel₀ hroot.ne'
  have hnz : (n:ℝ)*z^2=1 := by rw [← hsq,← mul_pow,hz,one_pow]
  have h := quadratic E a b univ ∅ z
  have hc : ((roots E ∅).card : ℝ) ≤ n := by
    exact_mod_cast (show (roots E ∅).card ≤ n by simpa using (roots E ∅).card_le_univ)
  have hc' := mul_le_mul_of_nonneg_right hc (sq_nonneg z)
  let p := avg univ (flag E a b ∅)
  have hp : p*(1-p) ≤ 1 := by nlinarith [sq_nonneg (p-1/2)]
  change _ ≤ 2*_ * z^2+p*(1-p) at h
  rw [bridge_as_delta]
  have hb : 2*z*delta univ (flag E a b ∅) ≤ 3 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hb hroot.le
  nlinarith only [hmul, hroot.le, show Real.sqrt n * (2*z*delta univ (flag E a b ∅)) =
    2*delta univ (flag E a b ∅) by linear_combination 2*delta univ (flag E a b ∅)*hz]

theorem sublinear : Tendsto (fun n : ℕ => (2*Real.sqrt n)/(n:ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (2:ℝ))).div_atTop
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  change 2 / Real.sqrt (n:ℝ) = _
  have hs := Real.sq_sqrt (show (0:ℝ)≤n by positivity)
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  field_simp [hp.ne', (Real.sqrt_pos.mpr hp).ne']
  nlinarith

end OMA.Aux356093

theorem OMA.solution : type_of% @OMA.S_mo_356093.main := by
  exact ⟨fun n => 2*Real.sqrt n, OMA.Aux356093.sublinear, fun _ _ => OMA.Aux356093.root_bound⟩
