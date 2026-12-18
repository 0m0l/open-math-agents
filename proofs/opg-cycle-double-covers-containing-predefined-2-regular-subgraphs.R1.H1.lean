import OMAReductions.R_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs_R1

/- The bridgeless list version below is due to @mjkang-estrella,
   PR #219250, proofs/wp-cycle-double-cover-conjecture.lean,
   blob 37d6b1f37f007c8007afd405b7b079b8646c44d5.
   The final transfer to a set of subgraphs uses cubicity to separate
   equal-looking layers. List multiplicities cannot simply be dropped. -/

namespace OMA.X_wp_cycle_double_cover_conjecture

open scoped BigOperators

abbrev Bit := ZMod 2
abbrev Vec := Fin 3 → Bit

def dot (x y : Vec) : Bit := ∑ i, x i * y i

lemma bit_zero_or_one (x : Bit) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma bit_add_self (x : Bit) : x + x = 0 := by
  fin_cases x <;> decide

lemma vec_add_self (x : Vec) : x + x = 0 := by
  ext i
  exact bit_add_self (x i)

lemma dot_add_left (x y z : Vec) : dot (x + y) z = dot x z + dot y z := by
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma dot_add_right (x y z : Vec) : dot x (y + z) = dot x y + dot x z := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma dot_zero_left (x : Vec) : dot 0 x = 0 := by simp [dot]
lemma dot_zero_right (x : Vec) : dot x 0 = 0 := by simp [dot]

lemma eq_of_add_eq_zero {x y : Vec} (h : x + y = 0) : x = y := by
  calc
    x = (x + y) + y := by rw [add_assoc, vec_add_self, add_zero]
    _ = y := by rw [h, zero_add]

lemma vec_eq_add {x y z : Vec} (h : x + y + z = 0) : z = x + y :=
  (eq_of_add_eq_zero h).symm

lemma bit_eq_of_add_eq_zero {x y : Bit} (h : x + y = 0) : x = y := by
  calc
    x = (x + y) + y := by rw [add_assoc, bit_add_self, add_zero]
    _ = y := by rw [h, zero_add]

set_option synthInstance.maxSize 512 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
lemma dual_two_orthogonal : ∀ (a b x y : Vec), a ≠ 0 → b ≠ 0 → a ≠ b → x ≠ 0 → y ≠ 0 →
    dot x a = 0 → dot x b = 0 → dot y a = 0 → dot y b = 0 → x = y := by
  have aux : ∀ a b x y : Vec, (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ x ≠ 0 ∧ y ≠ 0 ∧
      dot x a = 0 ∧ dot x b = 0 ∧ dot y a = 0 ∧ dot y b = 0) → x = y := by
    decide +kernel
  intro a b x y ha hb hab hx hy hxa hxb hya hyb
  exact aux a b x y ⟨ha, hb, hab, hx, hy, hxa, hxb, hya, hyb⟩

-- For a cubic vertex, the common off-diagonal scalar equals the parity of the nonzero dual values.
lemma local_parity (a b c x y z : Vec) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hp : a + b + c = 0) (hh : x + y + z = 0)
    (hxa : dot x a = 0) (hyb : dot y b = 0) (hzc : dot z c = 0) :
    dot x b + dot y a + dot z a =
      (if x = 0 then 0 else 1) + (if y = 0 then 0 else 1) + (if z = 0 then 0 else 1) := by
  classical
  have hc' := vec_eq_add hp
  have hz' := vec_eq_add hh
  have hab : a ≠ b := by
    intro h
    exact hc (by rw [hc', h, vec_add_self])
  have hza : dot z a = dot y a := by rw [hz', dot_add_left, hxa, zero_add]
  have hzb : dot z b = dot x b := by rw [hz', dot_add_left, hyb, add_zero]
  have hxy : dot y a = dot x b := by
    apply bit_eq_of_add_eq_zero
    rw [hc', dot_add_right, hza, hzb] at hzc
    exact hzc
  have ht : dot x b + dot y a + dot z a = dot x b := by
    rw [hza, hxy, bit_add_self, zero_add]
  rw [ht]
  by_cases h0 : dot x b = 0
  · have hy0 : dot y a = 0 := hxy.trans h0
    by_cases hx : x = 0
    · have hz : z = y := by rw [hz', hx, zero_add]
      simp [hx, hz, bit_add_self, dot_zero_left]
    by_cases hy : y = 0
    · have hz : z = x := by rw [hz', hy, add_zero]
      simp [h0, hy, hz, hx, bit_add_self]
    have heq := dual_two_orthogonal a b x y ha hb hab hx hy hxa h0 hy0 hyb
    have hz : z = 0 := by rw [hz', heq, vec_add_self]
    simp [h0, hx, hy, hz, bit_add_self]
  · have hx : x ≠ 0 := by intro h; exact h0 (h ▸ dot_zero_left b)
    have hy : y ≠ 0 := by intro h; exact h0 (hxy.symm.trans (h ▸ dot_zero_left a))
    have hz : z ≠ 0 := by intro h; exact h0 (hzb.symm.trans (h ▸ dot_zero_left b))
    suffices dot x b = 1 by simpa [hx, hy, hz, bit_add_self] using this
    have bit_one (t : Bit) (h : t ≠ 0) : t = 1 := by
      fin_cases t <;> first | rfl | exact (h rfl).elim
    exact bit_one _ h0

section Incidence

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def incident (u v : E → V) (w : V) : Finset E :=
  Finset.univ.filter (fun e => u e = w ∨ v e = w)

lemma mem_incident (u v : E → V) (w : V) (e : E) :
    e ∈ incident u v w ↔ u e = w ∨ v e = w := by simp [incident]

lemma sum_incident (u v : E → V) (h : ∀ e, u e ≠ v e) {A : Type} [AddCommMonoid A]
    (f : V → E → A) :
    (∑ w, ∑ e ∈ incident u v w, f w e) = ∑ e, (f (u e) e + f (v e) e) := by
  classical
  simp only [incident, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  have he (w : V) : (if u e = w ∨ v e = w then f w e else 0) =
      (if u e = w then f w e else 0) + (if v e = w then f w e else 0) := by
    by_cases hu : u e = w
    · have hv : v e ≠ w := by intro h'; exact h e (hu.trans h'.symm)
      simp [hu, hv]
    · simp [hu]
  simp_rw [he, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma incident_three (u v : E → V) (w : V) (h : (incident u v w).card = 3) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ incident u v w = {a,b,c} := by
  exact Finset.card_eq_three.mp h

noncomputable def boundaryMap (u v : E → V) (p : E → Vec) :
    ((V → Vec) × (E → Bit)) →ₗ[Bit] (E → Vec) where
  toFun x e := x.1 (u e) + x.1 (v e) + x.2 e • p e
  map_add' x y := by
    ext e i
    change (x.1 (u e) i + y.1 (u e) i) + (x.1 (v e) i + y.1 (v e) i) +
      (x.2 e + y.2 e) * p e i = _
    change _ = (x.1 (u e) i + x.1 (v e) i + x.2 e * p e i) +
      (y.1 (u e) i + y.1 (v e) i + y.2 e * p e i)
    ring
  map_smul' r x := by
    ext e i
    change r * x.1 (u e) i + r * x.1 (v e) i + (r * x.2 e) * p e i =
      r * (x.1 (u e) i + x.1 (v e) i + x.2 e * p e i)
    ring

noncomputable def asDual (ψ : Module.Dual Bit (E → Vec)) (e : E) : Vec :=
  fun i => ψ (Pi.single e (Pi.single i 1))

lemma psi_single (ψ : Module.Dual Bit (E → Vec)) (e : E) (x : Vec) :
    ψ (Pi.single e x) = dot (asDual ψ e) x := by
  classical
  have hx : (∑ i, x i • (Pi.single i 1 : Vec)) = x := by
    ext i
    simp [Pi.single_apply, mul_ite]
  conv_lhs => rw [← hx]
  change ψ (LinearMap.single Bit (fun _ : E => Vec) e (∑ i, x i • (Pi.single i 1 : Vec))) = _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul]
  exact mul_comm _ _

lemma psi_sum (ψ : Module.Dual Bit (E → Vec)) (x : E → Vec) :
    ψ x = ∑ e, dot (asDual ψ e) (x e) := by
  classical
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  exact Finset.sum_congr rfl (fun e _ => psi_single ψ e (x e))

lemma add_apply_sum_incident (u v : E → V) (h : ∀ e, u e ≠ v e) (w : V) (x : Vec) :
    (fun e => (Pi.single w x : V → Vec) (u e) + (Pi.single w x : V → Vec) (v e)) =
      fun e => if e ∈ incident u v w then x else 0 := by
  funext e
  simp only [mem_incident]
  by_cases hu : u e = w
  · have hv : v e ≠ w := by intro h'; exact h e (hu.trans h'.symm)
    simp [Pi.single_apply, hu, hv]
  · simp [Pi.single_apply, hu]

lemma orthogonal_to_boundary (u v : E → V) (hne : ∀ e, u e ≠ v e) (p : E → Vec)
    (ψ : Module.Dual Bit (E → Vec)) (hψ : ψ ∈ (boundaryMap u v p).range.dualAnnihilator) :
    (∀ e, dot (asDual ψ e) (p e) = 0) ∧
    (∀ w, ∑ e ∈ incident u v w, asDual ψ e = 0) := by
  classical
  have vanish (x) : ψ (boundaryMap u v p x) = 0 :=
    (Submodule.mem_dualAnnihilator ψ).mp hψ _ ⟨x, rfl⟩
  constructor
  · intro e
    have hB : boundaryMap u v p (0, Pi.single e 1) = Pi.single e (p e) := by
      ext f i
      by_cases h : f = e <;> simp [boundaryMap, Pi.single_apply, h]
    have hvan := vanish (0, Pi.single e 1)
    rwa [hB, psi_single] at hvan
  · intro w
    ext i
    have hB : boundaryMap u v p (Pi.single w (Pi.single i 1), 0) =
        fun e => if e ∈ incident u v w then Pi.single i 1 else 0 := by
      simpa [boundaryMap] using
        add_apply_sum_incident u v hne w (Pi.single i 1)
    have hvan := vanish (Pi.single w (Pi.single i 1), 0)
    rw [hB, psi_sum] at hvan
    have hdot (e : E) : dot (asDual ψ e) (if e ∈ incident u v w then Pi.single i 1 else 0) =
        if e ∈ incident u v w then asDual ψ e i else 0 := by
      split_ifs <;> simp [dot, Pi.single_apply, mul_ite]
    simpa only [hdot, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_apply, Pi.zero_apply] using hvan

lemma same_partner_value {a b x : Vec} (hz : dot x (a + b) = 0) : dot x a = dot x b := by
  rw [dot_add_right] at hz
  exact bit_eq_of_add_eq_zero hz

lemma row_sum (u v : E → V) (p h : E → Vec) (partner : V → E → E) (w : V)
    (hc : (incident u v w).card = 3) (hp0 : ∀ e, p e ≠ 0)
    (hp : ∑ e ∈ incident u v w, p e = 0) (hh : ∑ e ∈ incident u v w, h e = 0)
    (hz : ∀ e, dot (h e) (p e) = 0)
    (hpartner : ∀ e ∈ incident u v w, partner w e ∈ incident u v w ∧ partner w e ≠ e) :
    (∑ e ∈ incident u v w, dot (h e) (p (partner w e))) =
      ∑ e ∈ incident u v w, (if h e = 0 then 0 else 1 : Bit) := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, hcard⟩ := incident_three u v w hc
  rw [hcard] at hp hh hpartner ⊢
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hab, hac, hbc,
    or_self, not_false_eq_true, Finset.sum_singleton] at hp hh ⊢
  rw [← add_assoc] at hp hh ⊢
  rw [← add_assoc]
  have hpA := hpartner a (by simp)
  have hpB := hpartner b (by simp)
  have hpC := hpartner c (by simp)
  have ha : dot (h a) (p (partner w a)) = dot (h a) (p b) := by
    have hc' := vec_eq_add hp
    have hbc' : p b + p c = p a := by
      rw [hc', add_left_comm, vec_add_self, add_zero]
    have hs := same_partner_value (a := p b) (b := p c) (x := h a) (by rw [hbc', hz])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpA
    rcases hpA with ⟨he | he | he, hne⟩
    · contradiction
    · rw [he]
    · rw [he, hs]
  have hb : dot (h b) (p (partner w b)) = dot (h b) (p a) := by
    have hc' := vec_eq_add hp
    have hac' : p a + p c = p b := by rw [hc', ← add_assoc, vec_add_self, zero_add]
    have hs := same_partner_value (a := p a) (b := p c) (x := h b) (by rw [hac', hz])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpB
    rcases hpB with ⟨he | he | he, hne⟩
    · rw [he]
    · contradiction
    · rw [he, hs]
  have hc'' : dot (h c) (p (partner w c)) = dot (h c) (p a) := by
    have hc' := vec_eq_add hp
    have hs := same_partner_value (a := p a) (b := p b) (x := h c) (by rw [← hc', hz])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpC
    rcases hpC with ⟨he | he | he, hne⟩
    · rw [he]
    · rw [he, hs]
    · contradiction
  rw [ha, hb, hc'']
  exact local_parity (p a) (p b) (p c) (h a) (h b) (h c)
    (hp0 a) (hp0 b) (hp0 c) hp hh (hz a) (hz b) (hz c)

-- Use the annihilator of the range to solve all endpoint compatibility equations at once.
lemma solve_potentials (u v : E → V) (hne : ∀ e, u e ≠ v e) (p : E → Vec)
    (hcard : ∀ w, (incident u v w).card = 3)
    (hp0 : ∀ e, p e ≠ 0) (hp : ∀ w, ∑ e ∈ incident u v w, p e = 0)
    (partner : V → E → E)
    (hpartner : ∀ w e, e ∈ incident u v w → partner w e ∈ incident u v w ∧ partner w e ≠ e) :
    ∃ (t : V → Vec) (l : E → Bit), ∀ e,
      t (u e) + t (v e) + l e • p e = p (partner (u e) e) + p (partner (v e) e) := by
  classical
  let d : E → Vec := fun e => p (partner (u e) e) + p (partner (v e) e)
  have hm : d ∈ (boundaryMap u v p).range := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro ψ hψ
    obtain ⟨hdot, hsum⟩ := orthogonal_to_boundary u v hne p ψ hψ
    rw [psi_sum]
    simp only [d, dot_add_right]
    rw [← sum_incident u v hne (fun w e => dot (asDual ψ e) (p (partner w e)))]
    simp_rw [fun w => row_sum u v p (asDual ψ) partner w (hcard w) hp0 (hp w) (hsum w) hdot
      (hpartner w)]
    rw [sum_incident u v hne (fun _ e => if asDual ψ e = 0 then 0 else 1)]
    simp [bit_add_self]
  obtain ⟨⟨t, l⟩, ht⟩ := hm
  exact ⟨t, l, fun e => congrFun ht e⟩

noncomputable def LabelsCover (u v : E → V) (P : E → Finset Vec) : Prop :=
  (∀ e, (P e).card = 2) ∧
  ∀ w c, ∑ e ∈ incident u v w, (if c ∈ P e then 1 else 0 : Bit) = 0

lemma labels_unswap {x y d : Vec} (h : x + d = y) :
    ({x, x + d} : Finset Vec) = {y, y + d} := by
  classical
  have hd : y + d = x := by rw [← h, add_assoc, vec_add_self, add_zero]
  rw [h, hd]
  exact Finset.pair_comm _ _

lemma label_pair_at_vertex (t a b c : Vec) (h : a + b + c = 0) (q : Vec)
    (hq : q = b ∨ q = c) : ({t + q, t + q + a} : Finset Vec) = {t + b, t + c} := by
  classical
  have hb : b + a = c := by rw [add_comm, vec_eq_add h]
  rcases hq with hq | hq
  · rw [hq, add_assoc, hb]
  · have hc : c + a = b := by rw [← hb, add_assoc, vec_add_self, add_zero]
    rw [hq, add_assoc, hc]
    exact Finset.pair_comm _ _

lemma labelCoverCubic (u v : E → V) (hne : ∀ e, u e ≠ v e) (p : E → Vec)
    (hcard : ∀ w, (incident u v w).card = 3)
    (hp0 : ∀ e, p e ≠ 0) (hp : ∀ w, ∑ e ∈ incident u v w, p e = 0) :
    ∃ P : E → Finset Vec, LabelsCover u v P := by
  classical
  have hchoice (w : V) (e : E) (he : e ∈ incident u v w) :
      ∃ f, f ∈ incident u v w ∧ f ≠ e := by
    have hpos : 0 < ((incident u v w).erase e).card := by
      rw [Finset.card_erase_of_mem he, hcard]
      decide
    obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos
    exact ⟨f, Finset.mem_of_mem_erase hf, Finset.ne_of_mem_erase hf⟩
  let other (w : V) (e : E) := if h : e ∈ incident u v w then (hchoice w e h).choose else e
  have hother (w e) (he : e ∈ incident u v w) :
      other w e ∈ incident u v w ∧ other w e ≠ e := by
    simpa [other, he] using (hchoice w e he).choose_spec
  obtain ⟨t, l, ht⟩ := solve_potentials u v hne p hcard hp0 hp other hother
  let key (w : V) (e : E) := t w + p (other w e)
  let labels (w : V) (e : E) : Finset Vec := {key w e, key w e + p e}
  have hkeys (e) : key (u e) e + key (v e) e = l e • p e := by
    have hx := ht e
    have hx' : key (u e) e + key (v e) e + l e • p e = 0 := by
      calc
        _ = (t (u e) + t (v e) + l e • p e) + (p (other (u e) e) + p (other (v e) e)) := by
          dsimp [key]
          ac_rfl
        _ = 0 := by rw [hx, vec_add_self]
    exact eq_of_add_eq_zero hx'
  have hlabels (e) : labels (u e) e = labels (v e) e := by
    have he : key (u e) e + l e • p e = key (v e) e := by
      apply eq_of_add_eq_zero
      rw [add_right_comm, hkeys, vec_add_self]
    rcases bit_zero_or_one (l e) with h | h
    · simp only [h, zero_smul, add_zero] at he
      dsimp [labels]
      rw [he]
    · simp only [h, one_smul] at he
      exact labels_unswap he
  have hat (w e) (he : e ∈ incident u v w) : labels (u e) e = labels w e := by
    rcases (mem_incident u v w e).mp he with hu | hv
    · rw [hu]
    · rw [← hv, hlabels]
  refine ⟨fun e => labels (u e) e, ?_, ?_⟩
  · intro e
    have h : key (u e) e ≠ key (u e) e + p e := by
      intro he
      apply hp0 e
      exact add_left_cancel (by simpa only [add_zero] using he.symm :
        key (u e) e + p e = key (u e) e + 0)
    simp [labels, h]
  · intro w label
    calc
      _ = ∑ e ∈ incident u v w, (if label ∈ labels w e then 1 else 0 : Bit) := by
        apply Finset.sum_congr rfl
        intro e he
        simpa only [hat w e he]
      _ = 0 := ?_
    obtain ⟨a, b, c, hab, hac, hbc, hcard'⟩ := incident_three u v w (hcard w)
    have hsum := hp w
    rw [hcard'] at hsum ⊢
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hab, hac, hbc,
      or_self, not_false_eq_true, Finset.sum_singleton] at hsum ⊢
    rw [← add_assoc] at hsum ⊢
    have expr (e f g : E) (hzero : p e + p f + p g = 0)
        (he : e ∈ incident u v w) (heq : incident u v w = {e,f,g}) :
        labels w e = {t w + p f, t w + p g} := by
      apply label_pair_at_vertex (t w) (p e) (p f) (p g) hzero
      obtain ⟨hm, hne'⟩ := hother w e he
      rw [heq] at hm
      have hfg : other w e = f ∨ other w e = g := by simpa [hne'] using hm
      exact hfg.imp (congrArg p) (congrArg p)
    have ha := expr a b c hsum (by simp [hcard']) hcard'
    have hb := expr b a c (by simpa [add_comm (p b) (p a)] using hsum)
      (by simp [hcard']) (hcard'.trans (by ext x; simp [or_left_comm]))
    have hc := expr c a b (by simpa [add_left_comm, add_comm, add_assoc] using hsum)
      (by simp [hcard']) (hcard'.trans (by ext x; simp [or_left_comm, or_comm]))
    rw [ha, hb, hc]
    have hpa : p a ≠ p b := by
      intro he
      apply hp0 c
      simpa [he, vec_add_self] using hsum
    have hpb : p a ≠ p c := by
      intro he
      apply hp0 b
      rw [add_right_comm, he, vec_add_self, zero_add] at hsum
      exact hsum
    have hpc : p b ≠ p c := by
      intro he
      apply hp0 a
      simpa [he, add_assoc, vec_add_self] using hsum
    by_cases hA : label = t w + p a
    · have hB : label ≠ t w + p b := fun h => hpa (add_left_cancel (hA.symm.trans h))
      have hC : label ≠ t w + p c := fun h => hpb (add_left_cancel (hA.symm.trans h))
      simp [hA, hB, hC, hpa, hpb, hpc, Ne.symm hpa, Ne.symm hpb, Ne.symm hpc, bit_add_self]
    by_cases hB : label = t w + p b
    · have hC : label ≠ t w + p c := fun h => hpc (add_left_cancel (hB.symm.trans h))
      simp [hA, hB, hC, hpa, hpb, hpc, Ne.symm hpa, Ne.symm hpb, Ne.symm hpc, bit_add_self]
    by_cases hC : label = t w + p c <;> simp [hA, hB, hC, hpa, hpb, hpc, Ne.symm hpa, Ne.symm hpb, Ne.symm hpc, bit_add_self]

end Incidence

end OMA.X_wp_cycle_double_cover_conjecture

namespace OMA.X_wp_cycle_double_cover_conjecture

open scoped BigOperators
open Function Submodule Module

universe u

section Selection

variable {K : Type} [Field K] {M : Type u} [AddCommGroup M] [Module K M]
variable {ι : Type} [DecidableEq ι]

def subspaceSum (s : Finset ι) (U : ι → Submodule K M) : Submodule K M := ⨆ i ∈ s, U i

lemma le_subspaceSum {s : Finset ι} {U : ι → Submodule K M} {i : ι} (hi : i ∈ s) :
    U i ≤ subspaceSum s U := le_iSup_of_le i (le_iSup_of_le hi le_rfl)

lemma subspaceSum_union (s t : Finset ι) (U : ι → Submodule K M) :
    subspaceSum (s ∪ t) U = subspaceSum s U ⊔ subspaceSum t U := by
  apply le_antisymm
  · refine iSup₂_le fun i hi => ?_
    rcases Finset.mem_union.mp hi with hs | ht
    · exact (le_subspaceSum hs).trans le_sup_left
    · exact (le_subspaceSum ht).trans le_sup_right
  · apply sup_le
    · exact iSup₂_le fun i hi => le_subspaceSum (Finset.mem_union_left _ hi)
    · exact iSup₂_le fun i hi => le_subspaceSum (Finset.mem_union_right _ hi)

lemma subspaceSum_map {N : Type u} [AddCommGroup N] [Module K N] (f : M →ₗ[K] N)
    (s : Finset ι) (U : ι → Submodule K M) :
    subspaceSum s (fun i => (U i).map f) = (subspaceSum s U).map f := by
  simp [subspaceSum, Submodule.map_iSup]

lemma quotSpanRank [FiniteDimensional K M] (A B : Submodule K M) :
    finrank K (B.map A.mkQ) + finrank K A = finrank K ↥(A ⊔ B) := by
  have hA := A.finrank_quotient_add_finrank
  have hB := (B.map A.mkQ).finrank_quotient_add_finrank
  have hAB := (A ⊔ B).finrank_quotient_add_finrank
  rw [((Submodule.quotientQuotientEquivQuotientSup A B).finrank_eq)] at hB
  omega

lemma selection_glue (A : Submodule K M) (s t : Finset ι) (U : ι → Submodule K M)
    (hdisj : Disjoint s t)
    (x : ι → M) (hx : ∀ i ∈ s, x i ∈ U i ∧ x i ∈ A) (hx' : LinearIndepOn K x ↑s)
    (y : ι → M ⧸ A) (hy : ∀ i ∈ t, y i ∈ (U i).map A.mkQ)
    (hy' : LinearIndepOn K y ↑t) :
    ∃ z : ι → M, (∀ i ∈ s ∪ t, z i ∈ U i) ∧ LinearIndepOn K z ↑(s ∪ t) := by
  classical
  have hLift (i : ι) (hi : i ∈ t) : ∃ xi ∈ U i, A.mkQ xi = y i := hy i hi
  let z : ι → M := fun i => if hi : i ∈ t then (hLift i hi).choose else x i
  have hzs (i : ι) (hi : i ∈ s) : z i = x i := by
    have hn := Finset.disjoint_left.mp hdisj hi
    simp [z, hn]
  have hzt (i : ι) (hi : i ∈ t) : z i ∈ U i ∧ A.mkQ (z i) = y i := by
    simpa [z, hi] using (hLift i hi).choose_spec
  refine ⟨z, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with hs | ht
    · rw [hzs i hs]
      exact (hx i hs).1
    · exact (hzt i ht).1
  · rw [Finset.coe_union]
    have hzind : LinearIndepOn K z ↑s := hx'.congr (fun i hi => (hzs i hi).symm)
    apply hzind.union_of_quotient
    have hA : span K (z '' (↑s : Set ι)) ≤ A := by
      refine span_le.mpr ?_
      rintro _ ⟨i, hi, rfl⟩
      rw [hzs i hi]
      exact (hx i hi).2
    have hl : LinearIndepOn K (A.mkQ ∘ z) ↑t := hy'.congr (fun i hi => (hzt i hi).2.symm)
    let f := (span K (z '' (↑s : Set ι))).mapQ A (LinearMap.id : M →ₗ[K] M) hA
    apply LinearIndepOn.of_comp (f := f)
    exact hl.congr (fun i _ => by rfl)

-- A tight proper set splits the independent selection problem into a subspace and its quotient.
set_option maxHeartbeats 3000000 in
lemma linear_selection (s : Finset ι) :
    ∀ (M : Type u) [AddCommGroup M] [Module K M] [FiniteDimensional K M],
      ∀ U : ι → Submodule K M,
        (∀ t ⊆ s, t.card ≤ finrank K (subspaceSum t U)) →
        ∃ z : ι → M, (∀ i ∈ s, z i ∈ U i) ∧ LinearIndepOn K z ↑s := by
  classical
  refine s.strongInductionOn ?_
  intro s ih
  intro M _ _ _ U h
  by_cases hn : s.Nonempty
  · by_cases htight : ∃ t : Finset ι, t.Nonempty ∧ t ⊂ s ∧ t.card = finrank K (subspaceSum t U)
    · obtain ⟨t, ht0, hts, htr⟩ := htight
      let A := subspaceSum t U
      have hsub : t ⊆ s := Finset.ssubset_iff_subset_ne.mp hts |>.1
      obtain ⟨x, hx, hx'⟩ := ih t hts M U (fun r hr => h r (hr.trans hsub))
      have hrest : s \ t ⊂ s := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨Finset.sdiff_subset, ?_⟩
        obtain ⟨i, hi⟩ := ht0
        intro he
        exact (Finset.mem_sdiff.mp (he ▸ hsub hi)).2 hi
      have hquot (r : Finset ι) (hr : r ⊆ s \ t) :
          r.card ≤ finrank K (subspaceSum r (fun i => (U i).map A.mkQ)) := by
        have hdr : Disjoint t r := Finset.disjoint_left.mpr fun i hi hir =>
          (Finset.mem_sdiff.mp (hr hir)).2 hi
        have hl := h (t ∪ r) (Finset.union_subset hsub (hr.trans Finset.sdiff_subset))
        rw [Finset.card_union_of_disjoint hdr, subspaceSum_union] at hl
        rw [subspaceSum_map]
        have happ := quotSpanRank A (subspaceSum r U)
        change t.card = finrank K A at htr
        change _ ≤ finrank K ↥(A ⊔ subspaceSum r U) at hl
        omega
      obtain ⟨y, hy, hy'⟩ := ih (s \ t) hrest (M ⧸ A) (fun i => (U i).map A.mkQ) hquot
      have hdisj : Disjoint t (s \ t) := Finset.disjoint_left.mpr fun _ hi hj =>
        (Finset.mem_sdiff.mp hj).2 hi
      have hun : t ∪ (s \ t) = s := Finset.union_sdiff_of_subset hsub
      simpa only [hun] using selection_glue A t (s \ t) U hdisj x
        (fun i hi => ⟨hx i hi, le_subspaceSum (U := U) hi (hx i hi)⟩) hx' y hy hy'
    · obtain ⟨a, ha⟩ := hn
      have hdim := h {a} (Finset.singleton_subset_iff.mpr ha)
      have heq : subspaceSum {a} U = U a := by simp [subspaceSum]
      rw [heq, Finset.card_singleton] at hdim
      have hU : U a ≠ ⊥ := by
        intro he
        simp [he] at hdim
      obtain ⟨x, hxU, hx0⟩ : ∃ x ∈ U a, x ≠ 0 := by
        by_contra! hh
        exact hU (le_antisymm (fun z hz => (Submodule.mem_bot K).mpr (hh z hz)) bot_le)
      let A := K ∙ x
      have hdimA : finrank K A = 1 := finrank_span_singleton hx0
      have hquot (r : Finset ι) (hr : r ⊆ s.erase a) :
          r.card ≤ finrank K (subspaceSum r (fun i => (U i).map A.mkQ)) := by
        by_cases hr0 : r.Nonempty
        · have hproper : r ⊂ s := lt_of_le_of_lt hr (Finset.erase_ssubset ha)
          have hstrict : r.card < finrank K (subspaceSum r U) :=
            lt_of_le_of_ne (h r (hr.trans (Finset.erase_subset _ _)))
              (fun he => htight ⟨r, hr0, hproper, he⟩)
          have hle := Submodule.finrank_mono (R := K) (le_sup_right : subspaceSum r U ≤ A ⊔ subspaceSum r U)
          have happ := quotSpanRank A (subspaceSum r U)
          rw [subspaceSum_map]
          omega
        · have he : r = ∅ := Finset.not_nonempty_iff_eq_empty.mp hr0
          simp [he]
      obtain ⟨y, hy, hy'⟩ := ih (s.erase a) (Finset.erase_ssubset ha) (M ⧸ A)
        (fun i => (U i).map A.mkQ) hquot
      have hdisj : Disjoint ({a} : Finset ι) (s.erase a) := by simp
      have hA : x ∈ A := Submodule.subset_span (by simp)
      have hxi : LinearIndepOn K (fun _ : ι => x) (↑({a} : Finset ι) : Set ι) := by
        simpa [LinearIndepOn] using hx0
      have hun : ({a} : Finset ι) ∪ s.erase a = s := by simpa using Finset.insert_erase ha
      simpa only [hun] using selection_glue A {a} (s.erase a) U hdisj (fun _ => x)
        (fun i hi => by simpa [Finset.mem_singleton.mp hi] using And.intro hxU hA) hxi y hy hy'
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    exact ⟨0, by simp [he], by simp [he]⟩

end Selection
end OMA.X_wp_cycle_double_cover_conjecture
namespace OMA.X_wp_cycle_double_cover_conjecture

open scoped BigOperators
open Function Submodule Module

section Flow

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def cutEdges (u v : E → V) (f : V → Bool) : Finset E :=
  Finset.univ.filter fun e => f (u e) ≠ f (v e)

def NoSingleCut (u v : E → V) : Prop :=
  ∀ f : V → Bool, (cutEdges u v f).card ≠ 1

def cutMap (u v : E → V) : (V → Bit) →ₗ[Bit] (E → Bit) where
  toFun f e := f (u e) + f (v e)
  map_add' f g := by
    funext e
    change (f (u e) + g (u e)) + (f (v e) + g (v e)) =
      (f (u e) + f (v e)) + (g (u e) + g (v e))
    ac_rfl
  map_smul' c f := by
    funext e
    exact (mul_add _ _ _).symm

abbrev CutQuot (u v : E → V) := (E → Bit) ⧸ (cutMap u v).range

noncomputable def projectEdge (u v : E → V) (e : E) : CutQuot u v :=
  (cutMap u v).range.mkQ (Pi.single e 1)

lemma cut_zero (u v : E → V) (f : V → Bit) :
    (cutMap u v).range.mkQ (cutMap u v f) = 0 :=
  Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨f, rfl⟩

lemma cut_edges_sum (u v : E → V) (f : V → Bool) :
    cutMap u v (fun a => if f a then 1 else 0) =
      ∑ e ∈ cutEdges u v f, (Pi.single e 1 : E → Bit) := by
  classical
  funext e
  rw [Finset.sum_apply]
  change (if f (u e) then 1 else 0 : Bit) + (if f (v e) then 1 else 0) = _
  cases hu : f (u e) <;> cases hv : f (v e) <;>
    simp [Pi.single_apply, Finset.sum_ite_eq', cutEdges, hu, hv, bit_add_self]

lemma cut_edges_project_sum (u v : E → V) (f : V → Bool) :
    ∑ e ∈ cutEdges u v f, projectEdge u v e = 0 := by
  simpa only [projectEdge, ← map_sum, ← cut_edges_sum] using
    cut_zero u v (fun a => if f a then 1 else 0)

lemma incident_project_sum (u v : E → V) (hne : ∀ e, u e ≠ v e) (w : V) :
    ∑ e ∈ incident u v w, projectEdge u v e = 0 := by
  classical
  have heq : incident u v w = cutEdges u v (fun a => decide (a = w)) := by
    ext e
    simp only [mem_incident, cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    by_cases hu : u e = w
    · have hv : v e ≠ w := fun h => hne e (hu.trans h.symm)
      simp [hu, hv]
    · by_cases hv : v e = w <;> simp [hu, hv]
  rw [heq]
  exact cut_edges_project_sum u v _

lemma small_cut_eq (u v : E → V) (f : V → Bool) (a b : E)
    (hab : a ≠ b) (h : cutEdges u v f = {a,b}) : projectEdge u v a = projectEdge u v b := by
  have hh := cut_edges_project_sum u v f
  rw [h, Finset.sum_insert (by simp [hab]), Finset.sum_singleton] at hh
  have hx : projectEdge u v b + (projectEdge u v b) = 0 := by
    unfold projectEdge
    rw [← map_add]
    have hz : (Pi.single b 1 : E → Bit) + Pi.single b 1 = 0 := by
      funext e
      exact bit_add_self _
    rw [hz, map_zero]
  calc
    _ = (projectEdge u v a + projectEdge u v b) + projectEdge u v b := by
      rw [add_assoc, hx, add_zero]
    _ = _ := by rw [hh, zero_add]

noncomputable def residual (u v : E → V) (s : Finset E) : SimpleGraph V :=
  SimpleGraph.fromRel (fun a b => ∃ e ∉ s, u e = a ∧ v e = b)

lemma residual_comp_eq (u v : E → V) (s : Finset E) (e : E) (he : e ∉ s) :
    (residual u v s).connectedComponentMk (u e) = (residual u v s).connectedComponentMk (v e) := by
  by_cases hh : u e = v e
  · rw [hh]
  apply SimpleGraph.ConnectedComponent.sound
  exact SimpleGraph.Adj.reachable ⟨hh, Or.inl ⟨e, he, rfl, rfl⟩⟩

lemma sum_comp_cuts {C : Type} [Fintype C] (u v : E → V) (q : V → C) (s : Finset E)
    (hs : ∀ e ∉ s, q (u e) = q (v e)) :
    (∑ c : C, (cutEdges u v (fun a => @decide (q a = c) (Classical.propDecidable _))).card) ≤
      2 * s.card := by
  classical
  simp only [cutEdges, Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ e : E, (if e ∈ s then 2 else 0 : ℕ) := by
      apply Finset.sum_le_sum
      intro e _
      by_cases he : e ∈ s
      · rw [if_pos he]
        calc
          _ ≤ ∑ c : C, ((if q (u e) = c then 1 else 0 : ℕ) +
              (if q (v e) = c then 1 else 0)) := by
            apply Finset.sum_le_sum
            intro c _
            by_cases h₁ : q (u e) = c <;> by_cases h₂ : q (v e) = c <;> simp [h₁, h₂]
          _ = 2 := by simp [Finset.sum_add_distrib, Finset.sum_ite_eq]
      · simp [he, hs e he]
    _ = _ := by rw [← Finset.sum_filter]; simp [mul_comm]

open scoped Classical in
lemma span_of_active_cuts (u v : E → V) (s : Finset E) :
    let C := (residual u v s).ConnectedComponent
    let q := (residual u v s).connectedComponentMk
    letI : Fintype C := Fintype.ofFinite _
    let cut (c : C) := cutEdges u v (fun a => @decide (q a = c) (Classical.propDecidable _))
    let active := Finset.univ.filter (fun c => (cut c).Nonempty)
    (cutMap u v).range ⊓ Pi.spanSubset Bit (↑s : Set E) ≤
      span Bit ((fun c : C => cutMap u v (fun a => if q a = c then 1 else 0)) '' (↑active : Set C)) := by
  classical
  dsimp only
  intro z hz
  obtain ⟨f, rfl⟩ := hz.1
  let G := residual u v s
  let q := G.connectedComponentMk
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have he (e : E) (he : e ∉ s) : f (u e) = f (v e) := by
    apply bit_eq_of_add_eq_zero
    exact Pi.mem_spanSubset_iff.mp hz.2 e he
  have ha (a b : V) : G.Adj a b → f a = f b := by
    intro h
    rcases h.2 with ⟨e, he', rfl, rfl⟩ | ⟨e, he', rfl, rfl⟩
    · exact he e he'
    · exact (he e he').symm
  have hp {a b : V} (p : G.Walk a b) : f a = f b := by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (ha _ _ h).trans ih
  let g : G.ConnectedComponent → Bit := SimpleGraph.ConnectedComponent.lift f (fun _ _ p _ => hp p)
  have hg : (∑ c : G.ConnectedComponent, g c • (fun a : V => if q a = c then 1 else 0 : V → Bit)) = f := by
    funext a
    rw [Finset.sum_apply]
    change ∑ c : G.ConnectedComponent, g c * (if q a = c then 1 else 0) = f a
    simp [mul_ite, Finset.sum_ite_eq, g, q]
  have hfg : cutMap u v f = ∑ c : G.ConnectedComponent, g c •
      cutMap u v (fun a => if q a = c then 1 else 0) := by
    nth_rw 1 [← hg]
    simp only [map_sum, map_smul]
  rw [hfg]
  apply Submodule.sum_mem
  intro c hc
  apply Submodule.smul_mem
  by_cases hh : (cutEdges u v (fun a => @decide (q a = c) (Classical.propDecidable _))).Nonempty
  · apply Submodule.subset_span
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩, rfl⟩
  · have hcut := Finset.not_nonempty_iff_eq_empty.mp hh
    have hz' := cut_edges_sum u v (fun a => @decide (q a = c) (Classical.propDecidable _))
    rw [hcut, Finset.sum_empty] at hz'
    simp only [decide_eq_true_eq] at hz'
    rw [hz']
    exact Submodule.zero_mem _

-- Discard repeated edge coordinates before counting residual components with nonempty cuts.
lemma project_rank (u v : E → V) (hcut : NoSingleCut u v) (s : Finset E)
    (hinj : Set.InjOn (projectEdge u v) (↑s : Set E)) :
    s.card ≤ 3 * finrank Bit (span Bit (projectEdge u v '' (↑s : Set E))) := by
  classical
  let G := residual u v s
  let q := G.connectedComponentMk
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let cut (c : G.ConnectedComponent) := cutEdges u v (fun a => decide (q a = c))
  let active := Finset.univ.filter (fun c => (cut c).Nonempty)
  have hsub (c : G.ConnectedComponent) : cut c ⊆ s := by
    intro e he
    by_contra hs
    have hc := residual_comp_eq u v s e hs
    simp only [cut, cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact he (by simp [q, G, hc])
  have hthree (c : G.ConnectedComponent) (hc : c ∈ active) : 3 ≤ (cut c).card := by
    have hc0 := Finset.card_pos.mpr (Finset.mem_filter.mp hc).2
    have hc1 : (cut c).card ≠ 1 := hcut (fun a => decide (q a = c))
    by_contra! hh
    have hc2 : (cut c).card = 2 := by omega
    obtain ⟨a,b,hab,heq⟩ := Finset.card_eq_two.mp hc2
    have ha : a ∈ cut c := by simp [heq]
    have hb : b ∈ cut c := by simp [heq]
    exact hab (hinj (hsub c ha) (hsub c hb) (small_cut_eq u v _ a b hab heq))
  have hcBound : 3 * active.card ≤ 2 * s.card := calc
    _ = ∑ c ∈ active, 3 := by simp [mul_comm]
    _ ≤ ∑ c ∈ active, (cut c).card := Finset.sum_le_sum hthree
    _ = ∑ c, (cut c).card := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro c _ hc
      by_contra! hz
      exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega)⟩)
    _ ≤ _ := sum_comp_cuts u v q s (residual_comp_eq u v s)
  let A := (cutMap u v).range
  let B := Pi.spanSubset Bit (↑s : Set E)
  have hB : finrank Bit B = s.card := by simpa [B] using (Pi.dim_spanSubset (R := Bit) (s := (↑s : Set E)))
  have hMap : B.map A.mkQ = span Bit (projectEdge u v '' (↑s : Set E)) := by
    rw [show B = span Bit (Pi.basisFun Bit E '' (↑s : Set E)) from rfl, Submodule.map_span,
      Set.image_image]
    congr 2
    funext e
    congr 1
    simp [Pi.basisFun_apply]
  have hrank : finrank Bit ↥(A ⊓ B) ≤ active.card := by
    refine (Submodule.finrank_mono (span_of_active_cuts u v s)).trans ?_
    let f : G.ConnectedComponent → (E → Bit) := fun c => cutMap u v (fun a => if q a = c then 1 else 0)
    change finrank Bit (span Bit (f '' (↑active : Set G.ConnectedComponent))) ≤ active.card
    rw [← Finset.coe_image]
    exact (finrank_span_finset_le_card (R := Bit) (active.image f)).trans Finset.card_image_le
  have hq := quotSpanRank A B
  have hs := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [hMap] at hq
  have hq' : finrank Bit (span Bit (projectEdge u v '' (↑s : Set E))) + finrank Bit A = finrank Bit ↥(A ⊔ B) := hq
  omega

end Flow
end OMA.X_wp_cycle_double_cover_conjecture

namespace OMA.X_wp_cycle_double_cover_conjecture

open scoped BigOperators
open Submodule Module

section PowerSpace

variable {M : Type} [AddCommGroup M] [Module Bit M]

noncomputable def triple (P : Submodule Bit M) : Submodule Bit (Fin 3 → M) :=
  Submodule.pi Set.univ (fun _ => P)

noncomputable def tripleEquiv (P : Submodule Bit M) : triple P ≃ₗ[Bit] (Fin 3 → P) where
  toFun x i := ⟨x.val i, x.prop i trivial⟩
  invFun x := ⟨fun i => (x i).val, fun i _ => (x i).prop⟩
  left_inv x := by ext i; rfl
  right_inv x := by ext i; rfl
  map_add' x y := by ext i; rfl
  map_smul' r x := by ext i; rfl

lemma triple_rank [FiniteDimensional Bit M] (P : Submodule Bit M) :
    finrank Bit (triple P) = 3 * finrank Bit P := by
  rw [(tripleEquiv P).finrank_eq, Module.finrank_pi_fintype]
  simp

set_option maxHeartbeats 2000000 in
lemma triple_span {I : Type} [DecidableEq I] (s : Finset I) (q : I → M) :
    subspaceSum s (fun i => triple (Bit ∙ q i)) = triple (span Bit (q '' (↑s : Set I))) := by
  classical
  have hspan : span Bit (q '' (↑s : Set I)) = subspaceSum s (fun x => Bit ∙ q x) := by
    apply le_antisymm
    · rw [span_le]
      rintro _ ⟨x, hx, rfl⟩
      exact le_subspaceSum hx (mem_span_singleton_self (q x))
    · apply iSup₂_le
      intro i hi
      exact (span_singleton_le_iff_mem _ _).mpr (subset_span ⟨i, hi, rfl⟩)
  apply le_antisymm
  · apply iSup₂_le
    intro i hi
    apply Submodule.pi_mono
    intro j _
    rw [hspan]
    exact le_subspaceSum (U := fun x => Bit ∙ q x) hi
  · rw [triple, ← Submodule.iSup_map_single]
    apply iSup_le
    intro j
    rw [hspan, ← subspaceSum_map]
    apply iSup₂_le
    intro i hi
    have hpi : (Bit ∙ q i).map (LinearMap.single Bit (fun _ : Fin 3 => M) j) ≤ triple (Bit ∙ q i) :=
      map_le_iff_le_comap.mpr (le_comap_single_pi (fun _ : Fin 3 => Bit ∙ q i))
    exact hpi.trans (le_subspaceSum (U := fun x => triple (Bit ∙ q x)) hi)

end PowerSpace

section Existence

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

-- Independently select from the three copies of each edge line, then use a single dual functional.
lemma nonzeroFlow (u v : E → V) (hne : ∀ e, u e ≠ v e) (hcut : NoSingleCut u v) :
    ∃ p : E → Vec, (∀ e, p e ≠ 0) ∧ (∀ w, ∑ e ∈ incident u v w, p e = 0) := by
  classical
  let Q := CutQuot u v
  let q := projectEdge u v
  let s : Finset Q := Finset.univ.image q
  have hr (t : Finset Q) (ht : t ⊆ s) :
      t.card ≤ finrank Bit (subspaceSum t (fun x => triple (Bit ∙ x))) := by
    have hex (x : t) : ∃ e, q e = x.val := by
      have hx := ht x.prop
      obtain ⟨e, _, he⟩ := Finset.mem_image.mp hx
      exact ⟨e, he⟩
    choose p hp using hex
    have hpinj : Function.Injective p := by
      intro a b h
      apply Subtype.ext
      rw [← hp a, ← hp b, h]
    let r : Finset E := Finset.univ.image p
    have hind : Set.InjOn q (↑r : Set E) := by
      intro a ha b hb he
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
      have hxy : x = y := Subtype.ext (by simpa only [hp] using he)
      rw [hxy]
    have hcard : r.card = t.card := by rw [Finset.card_image_of_injective _ hpinj]; simp
    have himage : q '' (↑r : Set E) = (↑t : Set Q) := by
      ext x
      constructor
      · rintro ⟨e, he, rfl⟩
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp he
        rw [hp y]
        exact y.prop
      · intro hx
        exact ⟨p ⟨x, hx⟩, Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩, hp _⟩
    have hl := project_rank u v hcut r hind
    change r.card ≤ 3 * finrank Bit (span Bit (q '' (↑r : Set E))) at hl
    rw [hcard, himage] at hl
    have he := triple_span t (fun x : Q => x)
    rw [he, triple_rank]
    rw [show (fun x : Q => x) '' (↑t : Set Q) = (↑t : Set Q) from Set.image_id _]
    exact hl
  obtain ⟨z, hz, hzind⟩ := linear_selection s (Fin 3 → Q) (fun x => triple (Bit ∙ x)) hr
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_eq_one hzind
  let p (e : E) (j : Fin 3) := f (Pi.single j (q e))
  refine ⟨p, ?_, ?_⟩
  · intro e he
    have hmem : q e ∈ s := Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩
    have hco (j : Fin 3) : ∃ a : Bit, a • q e = z (q e) j :=
      mem_span_singleton.mp (hz (q e) hmem j trivial)
    choose a ha using hco
    have hg : z (q e) = ∑ j, a j • (Pi.single j (q e)) := by
      funext j
      rw [Finset.sum_apply, ← ha j]
      simp [Pi.single_apply, smul_ite, Finset.sum_ite_eq']
    have hv := hf (q e) hmem
    rw [hg, map_sum] at hv
    simp only [map_smul] at hv
    change (∑ j, a j • p e j) = (1 : Bit) at hv
    simpa [he] using hv
  · intro w
    funext j
    rw [Finset.sum_apply]
    change ∑ e ∈ incident u v w, f (LinearMap.single Bit (fun _ : Fin 3 => Q) j (q e)) = 0
    rw [← map_sum, ← map_sum]
    change f (LinearMap.single Bit (fun _ : Fin 3 => Q) j (∑ e ∈ incident u v w, projectEdge u v e)) = 0
    rw [incident_project_sum u v hne w, map_zero, map_zero]

end Existence
end OMA.X_wp_cycle_double_cover_conjecture
namespace OMA.X_wp_cycle_double_cover_conjecture

open scoped BigOperators

section Expand

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

abbrev Port (E : Type) := E × Bool

def portVertex (u v : E → V) (a : Port E) : V := if a.2 then v a.1 else u a.1

lemma incident_eq_vertexCut (u v : E → V) (hne : ∀ e, u e ≠ v e) (w : V) :
    incident u v w = cutEdges u v (fun a => decide (a = w)) := by
  ext e
  simp only [mem_incident, cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  by_cases hu : u e = w
  · have hv : v e ≠ w := fun h => hne e (hu.trans h.symm)
    simp [hu, hv]
  · by_cases hv : v e = w <;> simp [hu, hv]

lemma portFiber_card (u v : E → V) (hne : ∀ e, u e ≠ v e) (hn : NoSingleCut u v)
    (d : Port E) : 2 ≤ Fintype.card {a // portVertex u v a = portVertex u v d} := by
  classical
  let w := portVertex u v d
  have hd : d.1 ∈ incident u v w := by
    rw [mem_incident]
    cases h : d.2 <;> simp [w, portVertex, h]
  have hpos : 0 < (incident u v w).card := Finset.card_pos.mpr ⟨_, hd⟩
  have hn1 : (incident u v w).card ≠ 1 := by
    rw [incident_eq_vertexCut u v hne]
    exact hn _
  have hn2 : 2 ≤ (incident u v w).card := by omega
  let f : (incident u v w) → {a : Port E // portVertex u v a = w} := fun e =>
    ⟨(e.val, decide (v e.val = w)), by
      have he := (mem_incident u v w e.val).mp e.prop
      by_cases h : v e.val = w
      · simp [portVertex, h]
      · simp [portVertex, h, he.resolve_right h]⟩
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun a => a.val.1) h)
  exact hn2.trans (by simpa using Fintype.card_le_of_injective f hi)

noncomputable def fiberRotate (u v : E → V) (w : V) :
    Equiv.Perm {a : Port E // portVertex u v a = w} :=
  let e := Fintype.equivFin {a : Port E // portVertex u v a = w}
  e.trans ((finRotate _).trans e.symm)

-- Put the ports of each original vertex on a cyclic ring.
noncomputable def ringPerm (u v : E → V) : Equiv.Perm (Port E) :=
  let e := Equiv.sigmaFiberEquiv (portVertex u v)
  e.symm.trans ((Equiv.sigmaCongrRight (fiberRotate u v)).trans e)

lemma ring_preserves (u v : E → V) (d : Port E) :
    portVertex u v (ringPerm u v d) = portVertex u v d :=
  (fiberRotate u v (portVertex u v d) ⟨d, rfl⟩).prop

lemma ring_noFix (u v : E → V) (hne : ∀ e, u e ≠ v e) (hn : NoSingleCut u v)
    (d : Port E) : ringPerm u v d ≠ d := by
  let w := portVertex u v d
  let e := Fintype.equivFin {a : Port E // portVertex u v a = w}
  intro h
  have h' : finRotate _ (e ⟨d, rfl⟩) = e ⟨d, rfl⟩ := by
    change (e.symm (finRotate _ (e ⟨d, rfl⟩))).val = d at h
    have hh : e.symm (finRotate _ (e ⟨d, rfl⟩)) = ⟨d, rfl⟩ := Subtype.ext h
    simpa only [Equiv.apply_symm_apply] using congrArg e hh
  have hs := support_finRotate_of_le (portFiber_card u v hne hn d)
  have hm : e ⟨d, rfl⟩ ∈ (finRotate _).support := by rw [hs]; exact Finset.mem_univ _
  exact (Equiv.Perm.mem_support.mp hm) h'

lemma constant_finRotate {n : ℕ} {X : Type} (f : Fin n → X)
    (hf : ∀ i, f (finRotate n i) = f i) (i j : Fin n) : f i = f j := by
  haveI := i.neZero
  have hi (k : ℕ) (a : Fin n) : f ((finRotate n)^[k] a) = f a := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', hf, ih]
  have h := hi (j - i).val i
  rw [← finCycle_eq_finRotate_iterate, finCycle_apply, add_sub_cancel] at h
  exact h.symm

lemma ring_constant (u v : E → V) {X : Type} (f : Port E → X)
    (hf : ∀ d, f (ringPerm u v d) = f d) (a b : Port E)
    (hab : portVertex u v a = portVertex u v b) : f a = f b := by
  let k := Fintype.equivFin {d : Port E // portVertex u v d = portVertex u v b}
  let g (i : Fin _) := f (k.symm i).val
  have hrot (i : Fin _) : g (finRotate _ i) = g i := by
    obtain ⟨⟨d, hd⟩, rfl⟩ := k.surjective i
    have he (w : V) (x : {d : Port E // portVertex u v d = w}) :
        (fiberRotate u v w x).val = ringPerm u v x.val := by
      obtain ⟨a, ha⟩ := x
      subst w
      rfl
    change f ((fiberRotate u v (portVertex u v b) ⟨d, hd⟩).val) = f (k.symm (k ⟨d, hd⟩)).val
    rw [he, k.symm_apply_apply]
    exact hf d
  simpa [g] using constant_finRotate g hrot (k ⟨a, hab⟩) (k ⟨b, rfl⟩)

def expandU (σ : Equiv.Perm (Port E)) : E ⊕ Port E → Port E
  | Sum.inl e => (e, false)
  | Sum.inr d => d

def expandV (σ : Equiv.Perm (Port E)) : E ⊕ Port E → Port E
  | Sum.inl e => (e, true)
  | Sum.inr d => σ d

lemma expand_degree (σ : Equiv.Perm (Port E)) (hσ : ∀ d, σ d ≠ d) (d : Port E) :
    (incident (expandU σ) (expandV σ) d).card = 3 := by
  classical
  have heq : incident (expandU σ) (expandV σ) d =
      {Sum.inl d.1, Sum.inr d, Sum.inr (σ.symm d)} := by
    ext e
    rcases d with ⟨a,b⟩
    cases e with
    | inl e => cases b <;> simp [mem_incident, expandU, expandV]
    | inr e => simp [mem_incident, expandU, expandV, σ.eq_symm_apply]
  have hn : d ≠ σ.symm d := fun h => hσ d (σ.apply_eq_iff_eq_symm_apply.mpr h)
  rw [heq]
  simp [hn]

lemma expand_ends (σ : Equiv.Perm (Port E)) (hσ : ∀ d, σ d ≠ d) (e : E ⊕ Port E) :
    expandU σ e ≠ expandV σ e := by
  cases e with
  | inl e => simp [expandU, expandV]
  | inr d => exact (hσ d).symm

lemma ring_cut_parity (σ : Equiv.Perm (Port E)) (f : Port E → Bool) :
    (((Finset.univ.filter (fun d => f d ≠ f (σ d))).card : ℕ) : Bit) = 0 := by
  classical
  let g : Port E → Bit := fun d => if f d then 1 else 0
  have hg (d : Port E) : (if f d ≠ f (σ d) then 1 else 0 : Bit) = g d + g (σ d) := by
    cases h : f d <;> cases h' : f (σ d) <;> simp [g, h, h', bit_add_self]
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, hg,
    Finset.sum_add_distrib, Equiv.sum_comp σ g, bit_add_self]

lemma expand_cut (u v : E → V) (hn : NoSingleCut u v) :
    NoSingleCut (expandU (ringPerm u v)) (expandV (ringPerm u v)) := by
  classical
  let σ := ringPerm u v
  intro f hc
  let external : Finset E := Finset.univ.filter (fun e => f (e,false) ≠ f (e,true))
  let internal : Finset (Port E) := Finset.univ.filter (fun d => f d ≠ f (σ d))
  have heq : (cutEdges (expandU σ) (expandV σ) f).card = external.card + internal.card := by
    simp only [cutEdges, external, internal, Finset.card_filter, Fintype.sum_sum_type]
    rfl
  have hi := ring_cut_parity σ f
  have h0 : internal.card = 0 := by
    change (internal.card : Bit) = 0 at hi
    rw [ZMod.natCast_eq_zero_iff] at hi
    change (cutEdges (expandU σ) (expandV σ) f).card = 1 at hc
    omega
  have hr (d : Port E) : f (σ d) = f d := by
    by_contra h
    have hm : d ∈ internal := by simp [internal, Ne.symm h]
    have := Finset.card_pos.mpr ⟨d,hm⟩
    omega
  let g (w : V) : Bool := if h : ∃ d : Port E, portVertex u v d = w then f h.choose else false
  have hg (d : Port E) : g (portVertex u v d) = f d := by
    have hx : ∃ a : Port E, portVertex u v a = portVertex u v d := ⟨d, rfl⟩
    change (if h : ∃ a, portVertex u v a = portVertex u v d then f h.choose else false) = _
    rw [dif_pos hx]
    exact ring_constant u v f hr hx.choose d hx.choose_spec
  have hext : external = cutEdges u v g := by
    ext e
    have hleft := hg (e, false)
    have hright := hg (e, true)
    simp only [portVertex, Bool.false_eq_true, Bool.true_eq, if_false, if_true] at hleft hright
    simp [external, cutEdges, hleft, hright]
  apply hn g
  rw [← hext]
  change (cutEdges (expandU σ) (expandV σ) f).card = 1 at hc
  omega

lemma collapse_cover (u v : E → V) (hne : ∀ e, u e ≠ v e) (σ : Equiv.Perm (Port E))
    (hσ : ∀ d, σ d ≠ d) (hpres : ∀ d, portVertex u v (σ d) = portVertex u v d)
    (P : E ⊕ Port E → Finset Vec) (hP : LabelsCover (expandU σ) (expandV σ) P) :
    LabelsCover u v (P ∘ Sum.inl) := by
  classical
  refine ⟨fun e => hP.1 (.inl e), ?_⟩
  intro w c
  let g (e : E ⊕ Port E) : Bit := if c ∈ P e then 1 else 0
  have hh (d : Port E) : ∑ e ∈ incident (expandU σ) (expandV σ) d, g e = 0 := hP.2 d c
  have hs (d : Port E) : (∑ e ∈ incident (expandU σ) (expandV σ) d,
      (if portVertex u v d = w then g e else 0)) = 0 := by
    split_ifs <;> simp [hh]
  have ht := sum_incident (expandU σ) (expandV σ) (expand_ends σ hσ)
    (fun d e => if portVertex u v d = w then g e else 0)
  simp_rw [hs] at ht
  simp only [Finset.sum_const_zero, Fintype.sum_sum_type, expandU, expandV, portVertex,
    Bool.false_eq_true, Bool.true_eq, if_false, if_true] at ht
  have h0 : (∑ d : Port E,
      ((if portVertex u v d = w then g (.inr d) else 0) +
        (if portVertex u v (σ d) = w then g (.inr d) else 0))) = 0 := by
    simp [hpres, bit_add_self]
  have hExt : (∑ e : E, ((if u e = w then g (.inl e) else 0) +
      (if v e = w then g (.inl e) else 0))) = 0 := by
    change 0 = (∑ e : E, ((if u e = w then g (.inl e) else 0) +
      (if v e = w then g (.inl e) else 0))) + (∑ d : Port E,
      ((if portVertex u v d = w then g (.inr d) else 0) +
        (if portVertex u v (σ d) = w then g (.inr d) else 0))) at ht
    rwa [h0, add_zero, eq_comm] at ht
  rw [incident, Finset.sum_filter]
  convert hExt using 1
  apply Finset.sum_congr rfl
  intro e _
  by_cases hu : u e = w
  · have hv : v e ≠ w := fun h => hne e (hu.trans h.symm)
    simp [g, hu, hv, Function.comp_def]
  · simp [g, hu, Function.comp_def]

lemma labelCover (u v : E → V) (hne : ∀ e, u e ≠ v e) (hcut : NoSingleCut u v) :
    ∃ P : E → Finset Vec, LabelsCover u v P := by
  let σ := ringPerm u v
  have hσ := ring_noFix u v hne hcut
  obtain ⟨p, hp0, hp⟩ := nonzeroFlow (expandU σ) (expandV σ) (expand_ends σ hσ) (expand_cut u v hcut)
  obtain ⟨P, hP⟩ := labelCoverCubic (expandU σ) (expandV σ) (expand_ends σ hσ) p
    (expand_degree σ hσ) hp0 hp
  exact ⟨P ∘ Sum.inl, collapse_cover u v hne σ hσ (ring_preserves u v) P hP⟩

end Expand
end OMA.X_wp_cycle_double_cover_conjecture
namespace OMA.X_wp_cycle_double_cover_conjecture

open scoped BigOperators
open SimpleGraph

section Simple

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def edgeEnds (G : SimpleGraph V) (e : G.edgeSet) : V × V :=
  ((show ∃ p : V × V, s(p.1,p.2) = e.val from
    e.val.inductionOn (fun a b => ⟨(a,b), rfl⟩))).choose

lemma edgeEnds_eq (G : SimpleGraph V) (e : G.edgeSet) :
    s((edgeEnds G e).1,(edgeEnds G e).2) = e.val :=
  (show ∃ p : V × V, s(p.1,p.2) = e.val from
    e.val.inductionOn (fun a b => ⟨(a,b), rfl⟩)).choose_spec

lemma edgeEnds_adj (G : SimpleGraph V) (e : G.edgeSet) :
    G.Adj (edgeEnds G e).1 (edgeEnds G e).2 := by
  rw [← SimpleGraph.mem_edgeSet, edgeEnds_eq]
  exact e.prop

lemma same_color_for_noncrossing (G : SimpleGraph V) [Fintype G.edgeSet]
    (f : V → Bool) (a b : V) (hab : G.Adj a b)
    (hn : (⟨s(a,b), hab⟩ : G.edgeSet) ∉ cutEdges (fun e => (edgeEnds G e).1)
      (fun e => (edgeEnds G e).2) f) : f a = f b := by
  let e : G.edgeSet := ⟨s(a,b), hab⟩
  have h := edgeEnds_eq G e
  change s((edgeEnds G e).1,(edgeEnds G e).2) = s(a,b) at h
  have heq : f (edgeEnds G e).1 = f (edgeEnds G e).2 := by
    simpa [cutEdges, e] using hn
  rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · simpa [h₁,h₂] using heq
  · simpa [h₁,h₂] using heq.symm

lemma noSingleCut_simple (G : SimpleGraph V) [Fintype G.edgeSet]
    (hG : ∀ e ∈ G.edgeSet, ¬G.IsBridge e) :
    NoSingleCut (fun e => (edgeEnds G e).1) (fun e => (edgeEnds G e).2) := by
  classical
  intro f hc
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hc
  let a := (edgeEnds G e).1
  let b := (edgeEnds G e).2
  have hab : f a ≠ f b := by
    have hm : e ∈ cutEdges (fun e => (edgeEnds G e).1) (fun e => (edgeEnds G e).2) f := by simp [he]
    simpa [a,b,cutEdges] using hm
  have heq : s(a,b) = e.val := edgeEnds_eq G e
  have hbridge : ¬G.IsBridge s(a,b) := by rw [heq]; exact hG e.val e.prop
  rw [SimpleGraph.isBridge_iff, not_not] at hbridge
  obtain ⟨p⟩ := hbridge
  have hp {x y : V} (q : (G.deleteEdges {s(a,b)}).Walk x y) : f x = f y := by
    induction q with
    | nil => rfl
    | cons h _ ih =>
      obtain ⟨h₁,h₂⟩ := SimpleGraph.deleteEdges_adj.mp h
      have hf := same_color_for_noncrossing G f _ _ h₁ (by
        rw [he, Finset.mem_singleton]
        intro hh
        exact h₂ (Set.mem_singleton_iff.mpr ((congrArg Subtype.val hh).trans heq.symm)))
      exact hf.trans ih
  exact hab (hp p)

lemma noBridge_of_noSingleCut (G : SimpleGraph V) [Fintype G.edgeSet]
    (hG : NoSingleCut (fun e => (edgeEnds G e).1) (fun e => (edgeEnds G e).2)) :
    ∀ e ∈ G.edgeSet, ¬G.IsBridge e := by
  classical
  intro e he hb
  let e' : G.edgeSet := ⟨e, he⟩
  let a := (edgeEnds G e').1
  let b := (edgeEnds G e').2
  have heq : s(a,b) = e := edgeEnds_eq G e'
  let H := G.deleteEdges {e}
  have hab : ¬ H.Reachable a b := by
    dsimp [H]
    rw [← heq] at hb ⊢
    exact SimpleGraph.isBridge_iff.mp hb
  let f (x : V) := decide (H.Reachable a x)
  have hfa : f a = true := decide_eq_true SimpleGraph.Reachable.rfl
  have hfb : f b = false := decide_eq_false hab
  have hc : cutEdges (fun e => (edgeEnds G e).1) (fun e => (edgeEnds G e).2) f = {e'} := by
    ext d
    simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hd
      by_contra hne
      have hneq : d.val ≠ e := fun h => hne (Subtype.ext h)
      have had : H.Adj (edgeEnds G d).1 (edgeEnds G d).2 := by
        apply SimpleGraph.deleteEdges_adj.mpr
        exact ⟨edgeEnds_adj G d, by simpa [edgeEnds_eq] using hneq⟩
      have hiff : H.Reachable a (edgeEnds G d).1 ↔ H.Reachable a (edgeEnds G d).2 :=
        ⟨fun h => h.trans had.reachable, fun h => h.trans had.symm.reachable⟩
      exact hd (by simp [f, hiff])
    · rintro rfl
      change f a ≠ f b
      simp [hfa,hfb]
  exact hG f (by simp [hc])

noncomputable def edgeBoundary (F : Finset (Sym2 V)) (w : V) : Bit :=
  ∑ e ∈ F, (if w ∈ e then 1 else 0 : Bit)

lemma edgeFinset_map_subtype (G : SimpleGraph V) [Fintype G.edgeSet] :
    (Finset.univ : Finset G.edgeSet).map (Function.Embedding.subtype _) = G.edgeFinset := by
  ext e
  simp

lemma boundary_incident (G : SimpleGraph V) [Fintype G.edgeSet] (w : V) :
    edgeBoundary G.edgeFinset w =
      ∑ _ ∈ incident (fun e => (edgeEnds G e).1) (fun e => (edgeEnds G e).2) w, (1 : Bit) := by
  classical
  rw [edgeBoundary, ← edgeFinset_map_subtype, Finset.sum_map, incident, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  simp [← edgeEnds_eq G e, Sym2.mem_iff, eq_comm]

lemma even_noSingleCut (G : SimpleGraph V) [Fintype G.edgeSet]
    (hG : ∀ w, edgeBoundary G.edgeFinset w = 0) :
    NoSingleCut (fun e => (edgeEnds G e).1) (fun e => (edgeEnds G e).2) := by
  classical
  let u (e : G.edgeSet) := (edgeEnds G e).1
  let v (e : G.edgeSet) := (edgeEnds G e).2
  intro f h
  let g (w : V) : Bit := if f w then 1 else 0
  have hzero (w : V) : (∑ e ∈ incident u v w, g w) = 0 := by
    have hz := hG w
    rw [boundary_incident] at hz
    change (∑ e ∈ incident u v w, (1 : Bit)) = 0 at hz
    by_cases hw : f w = true <;> simp [g, hw, hz]
  have hsum := sum_incident u v (fun e => (edgeEnds_adj G e).ne) (fun w _ => g w)
  simp only [hzero, Finset.sum_const_zero] at hsum
  have heq (e : G.edgeSet) : g (u e) + g (v e) = (if f (u e) ≠ f (v e) then 1 else 0 : Bit) := by
    cases h₁ : f (u e) <;> cases h₂ : f (v e) <;> simp [g, h₁,h₂,bit_add_self]
  simp_rw [heq, ← Finset.sum_filter] at hsum
  have h' : (cutEdges u v f).card = 1 := h
  have hcard : ((cutEdges u v f).card : Bit) = ∑ _ ∈ cutEdges u v f, (1 : Bit) := by simp
  have hz : (1 : Bit) = 0 := by
    rw [h', Nat.cast_one] at hcard
    exact hcard.trans hsum.symm
  exact one_ne_zero hz

lemma walk_boundary (G : SimpleGraph V) {a b : V} (p : G.Walk a b) (w : V) :
    (p.edges.map (fun e => if w ∈ e then 1 else 0 : Sym2 V → Bit)).sum =
      (if w = a then 1 else 0 : Bit) + (if w = b then 1 else 0) := by
  classical
  induction p with
  | nil => simp [bit_add_self]
  | @cons a c _ hac p ih =>
    simp only [Walk.edges_cons, List.map_cons, List.sum_cons, ih, Sym2.mem_iff]
    have ha : (if w = a ∨ w = c then 1 else 0 : Bit) =
        (if w = a then 1 else 0) + (if w = c then 1 else 0) := by
      by_cases h : w = a
      · have h' : w ≠ c := fun he => hac.ne (h.symm.trans he)
        simp [h, h', hac.ne]
      · simp [h]
    rw [ha, add_assoc, ← add_assoc (if w = c then 1 else 0 : Bit), bit_add_self, zero_add]

lemma sum_toFinset_nodup {A M : Type} [DecidableEq A] [AddCommMonoid M]
    (l : List A) (h : l.Nodup) (f : A → M) :
    (∑ a ∈ l.toFinset, f a) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using (List.nodup_cons.mp h).1),
      List.map_cons, List.sum_cons, ih (List.nodup_cons.mp h).2]

lemma cycle_boundary (G : SimpleGraph V) {a : V} {p : G.Walk a a} (h : p.IsCycle) (w : V) :
    edgeBoundary p.edges.toFinset w = 0 := by
  classical
  rw [edgeBoundary, sum_toFinset_nodup _ h.isTrail.edges_nodup, walk_boundary]
  exact bit_add_self _

-- Remove one cycle at a time from the even edge set.
set_option maxHeartbeats 3000000 in
lemma cycles_of_even (G : SimpleGraph V) [Fintype G.edgeSet] (F : Finset (Sym2 V))
    (hF : F ⊆ G.edgeFinset) (hParity : ∀ w, edgeBoundary F w = 0) :
    ∃ L : List (Σ v : V, G.Walk v v), (∀ c ∈ L, c.2.IsCycle) ∧ ∀ e : Sym2 V,
      (L.filter fun c => decide (e ∈ c.2.edges)).length = if e ∈ F then 1 else 0 := by
  classical
  revert hF hParity
  refine F.strongInductionOn ?_
  intro F ih hF hParity
  by_cases h0 : F.Nonempty
  · let H := SimpleGraph.fromEdgeSet (↑F : Set (Sym2 V))
    have hH : H ≤ G := by
      apply (SimpleGraph.fromEdgeSet_le G).mpr
      exact fun e he => SimpleGraph.mem_edgeFinset.mp (hF he.1)
    have hEdge : H.edgeFinset = F := by
      ext e
      simp only [SimpleGraph.mem_edgeFinset, H, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
        Finset.mem_coe, SimpleGraph.mem_edgeFinset, Sym2.mem_diagSet]
      exact ⟨fun h => h.1, fun h => ⟨h, G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (hF h))⟩⟩
    have hEven (w) : edgeBoundary H.edgeFinset w = 0 := by rw [hEdge]; exact hParity w
    have hBridge := noBridge_of_noSingleCut H (even_noSingleCut H hEven)
    obtain ⟨e, he⟩ := h0
    have hHe : e ∈ H.edgeSet := by rw [← SimpleGraph.mem_edgeFinset, hEdge]; exact he
    have hcy := hBridge e hHe
    rw [SimpleGraph.isBridge_iff_forall_cycle_notMem hHe] at hcy
    push Not at hcy
    obtain ⟨v, p, hp, hpe⟩ := hcy
    let q := p.mapLe hH
    have hqe : q.edges = p.edges := p.edges_mapLe_eq_edges _
    have hq : q.IsCycle := hp.mapLe hH
    let D := q.edges.toFinset
    have hDF : D ⊆ F := by
      intro d hd
      rw [show d ∈ D ↔ d ∈ q.edges from List.mem_toFinset] at hd
      rw [hqe] at hd
      have hde := SimpleGraph.mem_edgeFinset.mpr (p.edges_subset_edgeSet hd)
      simpa [hEdge] using hde
    have hmem : e ∈ D := by simpa [D, hqe] using hpe
    have hsmall : F \ D ⊂ F := by
      apply Finset.ssubset_iff_subset_ne.mpr
      exact ⟨Finset.sdiff_subset, fun hf => (Finset.mem_sdiff.mp (hf ▸ he)).2 hmem⟩
    have hParity' (w) : edgeBoundary (F \ D) w = 0 := by
      have hu : (F \ D) ∪ D = F := Finset.sdiff_union_of_subset hDF
      have hd : Disjoint (F \ D) D := Finset.disjoint_left.mpr
        (fun _ ha hb => (Finset.mem_sdiff.mp ha).2 hb)
      have h := hParity w
      rw [← hu, edgeBoundary, Finset.sum_union hd] at h
      change edgeBoundary (F \ D) w + edgeBoundary D w = 0 at h
      rwa [show edgeBoundary D w = 0 from cycle_boundary G hq w, add_zero] at h
    obtain ⟨L, hL, hCount⟩ := ih (F \ D) hsmall (Finset.sdiff_subset.trans hF) hParity'
    refine ⟨⟨v,q⟩ :: L, ?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | h
      · exact hq
      · exact hL c h
    · intro x
      by_cases hx : x ∈ q.edges
      · have hd : x ∈ D := List.mem_toFinset.mpr hx
        simp [hx, hCount, hd, hDF hd]
      · have hd : x ∉ D := fun hh => hx (List.mem_toFinset.mp hh)
        simp [hx, hCount, hd]
  · have he : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp h0
    exact ⟨[], by simp, by simp [he]⟩

lemma cdc (G : SimpleGraph V) (hG : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) :
    ∃ L : List (Σ v : V, G.Walk v v), (∀ c ∈ L, c.2.IsCycle) ∧
      ∀ e ∈ G.edgeSet, (L.filter fun c => decide (e ∈ c.2.edges)).length = 2 := by
  classical
  let u (e : G.edgeSet) := (edgeEnds G e).1
  let v (e : G.edgeSet) := (edgeEnds G e).2
  obtain ⟨P,hP⟩ := labelCover u v (fun e => (edgeEnds_adj G e).ne) (noSingleCut_simple G hG)
  let F (c : Vec) : Finset (Sym2 V) :=
    ((Finset.univ : Finset G.edgeSet).filter fun e => c ∈ P e).map (Function.Embedding.subtype _)
  have hFG (c) : F c ⊆ G.edgeFinset := by
    rw [← edgeFinset_map_subtype G]
    exact Finset.map_subset_map.mpr (Finset.filter_subset _ _)
  have hEven (c w) : edgeBoundary (F c) w = 0 := by
    rw [edgeBoundary, Finset.sum_map, Finset.sum_filter]
    have hh := hP.2 w c
    rw [incident, Finset.sum_filter] at hh
    convert hh using 1
    apply Finset.sum_congr rfl
    intro e _
    have hmem : w ∈ e.val ↔ u e = w ∨ v e = w := by
      rw [← edgeEnds_eq G e, Sym2.mem_iff]
      exact or_congr eq_comm eq_comm
    simp only [Function.Embedding.subtype_apply, hmem]
    split_ifs <;> rfl
  choose L hL hcount using fun c => cycles_of_even G (F c) (hFG c) (hEven c)
  refine ⟨Finset.univ.toList.flatMap L, ?_, ?_⟩
  · intro c hc
    obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp hc
    exact hL x c hx
  · intro e he
    let e' : G.edgeSet := ⟨e,he⟩
    have hmem (c : Vec) : e ∈ F c ↔ c ∈ P e' := by
      constructor
      · intro hc
        obtain ⟨a, ha, h⟩ := Finset.mem_map.mp hc
        have hae : a = e' := Subtype.ext h
        exact hae ▸ (Finset.mem_filter.mp ha).2
      · intro hc
        exact Finset.mem_map.mpr ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩, rfl⟩
    rw [List.filter_flatMap, List.length_flatMap]
    simp_rw [hcount, hmem]
    rw [← sum_toFinset_nodup _ (Finset.nodup_toList _), Finset.toList_toFinset, ← Finset.sum_filter]
    simpa using hP.1 e'

end Simple
end OMA.X_wp_cycle_double_cover_conjecture


namespace LocalCover
open SimpleGraph OMA.S_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs
open scoped Sym2
variable {V I : Type} {G : SimpleGraph V}

def Covered (G : SimpleGraph V) : Prop :=
  ∃ S : Set G.Subgraph, (∀ C ∈ S, IsCycleSubgraph C) ∧
    ∀ e ∈ G.edgeSet, {C ∈ S | e ∈ C.edgeSet}.ncard = 2

/-- Layers need not be spanning 2-factors. Vertices can be isolated,
and a priori distinct indices can even describe the same graph. -/
structure Layers (G : SimpleGraph V) (L : I → SimpleGraph V) : Prop where
  sub : ∀ i, L i ≤ G
  two : ∀ i u v, (L i).Adj u v → ((L i).neighborSet u).ncard = 2
  count : ∀ u v, G.Adj u v → {i | (L i).Adj u v}.ncard = 2
variable {L : I → SimpleGraph V}

theorem exact_pair {X : Type} {s : Set X} (h : s.ncard = 2) {a b : X} (hab : a ≠ b)
    (ha : a ∈ s) (hb : b ∈ s) : s = {a,b} := by
  obtain ⟨x,y,hxy,eq⟩ := Set.ncard_eq_two.mp h
  rw [eq] at ha hb ⊢
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · contradiction
  · rfl
  · exact Set.pair_comm _ _
  · contradiction

/-- At a cubic vertex two distinct active layers cannot use the same pair
of incident edges. Otherwise the third edge has no available continuation. -/
theorem separate [Fintype V] [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 3)
    (h : Layers G L) {i j : I} (hne : i ≠ j) {u v : V} (hu : (L i).Adj u v) :
    (L i).neighborSet u ≠ (L j).neighborSet u := by
  intro eq
  have hc : (G.neighborSet u).ncard = 3 := by
    rw [← Set.fintypeCard_eq_ncard,card_neighborSet_eq_degree]
    exact reg u
  have hi := h.two i u v hu
  have sub : (L i).neighborSet u ⊆ G.neighborSet u := fun _ hz => h.sub i hz
  have ss : (L i).neighborSet u ⊂ G.neighborSet u := by
    refine ⟨sub,fun hb => ?_⟩
    rw [Set.Subset.antisymm sub hb,hc] at hi
    contradiction
  obtain ⟨w,hw,hout⟩ := (Set.ssubset_iff_of_subset sub).mp ss
  have allv : insert w ((L i).neighborSet u) = G.neighborSet u := by
    apply Set.eq_of_subset_of_ncard_le (Set.insert_subset hw sub)
    rw [Set.ncard_insert_of_notMem hout,hi,hc]
  obtain ⟨k,l,_,hk⟩ := Set.ncard_eq_two.mp (h.count u w hw)
  have kw : (L k).Adj u w := show k ∈ {a | (L a).Adj u w} from hk.symm ▸ Set.mem_insert _ _
  have small : (L k).neighborSet u ⊆ {w} := by
    intro z hz
    have hz' : z ∈ G.neighborSet u := h.sub k hz
    have hz'' := hz'
    rw [← allv] at hz'
    rcases hz' with hwz|hzi
    · exact hwz
    · have hzj : z ∈ (L j).neighborSet u := eq ▸ hzi
      have pair := exact_pair (h.count u z hz'') hne hzi hzj
      have kin : k ∈ {a | (L a).Adj u z} := hz
      rw [pair] at kin
      rcases kin with hki|hkj
      · subst k; exact (hout kw).elim
      · have : k = j := hkj
        subst k; exact (hout (eq.symm ▸ (show w ∈ (L j).neighborSet u from kw))).elim
  have bound := Set.ncard_le_ncard small
  rw [h.two k u w kw,Set.ncard_singleton] at bound
  omega
-- The component embedding below adapts @para1lel, PR 248202, to arbitrary layers.
private def inGraph {V : Type} {G K : SimpleGraph V} (hle : K ≤ G)
    (C : K.Subgraph) : G.Subgraph where
  verts := C.verts
  Adj := C.Adj
  adj_sub h := hle (C.adj_sub h)
  edge_vert := C.edge_vert
  symm := C.symm

def piece (h : Layers G L) (i : I) (C : (L i).ConnectedComponent) : G.Subgraph :=
  inGraph (h.sub i) C.toSubgraph

theorem piece_adj (h : Layers G L) (i : I) (C : (L i).ConnectedComponent) (u v : V) :
    (piece h i C).Adj u v ↔ u ∈ C.supp ∧ (L i).Adj u v := by
  change (u ∈ C.supp ∧ v ∈ C.supp ∧ (L i).Adj u v) ↔ _
  exact ⟨fun p => ⟨p.1,p.2.2⟩,fun p => ⟨p.1,(C.mem_supp_congr_adj p.2).mp p.1,p.2⟩⟩

theorem piece_neighbors (h : Layers G L) (i : I) (C : (L i).ConnectedComponent)
    {u : V} (hu : u ∈ C.supp) :
    (piece h i C).neighborSet u = (L i).neighborSet u := by
  ext v
  rw [Subgraph.mem_neighborSet,piece_adj,and_iff_right hu]
  rfl

theorem active_piece (h : Layers G L) (i : I) (C : (L i).ConnectedComponent)
    (active : ∀ u ∈ C.supp, ∃ v, (L i).Adj u v) : IsCycleSubgraph (piece h i C) := by
  constructor
  · exact ⟨C.connected_toSubgraph.coe⟩
  · intro u hu
    obtain ⟨v,hv⟩ := active u hu
    rw [piece_neighbors h i C hu]
    exact h.two i u v hv

theorem active_of_edge (K : SimpleGraph V) {a b : V} (hab : K.Adj a b) :
    ∀ u ∈ (K.connectedComponentMk a).supp, ∃ v, K.Adj u v := by
  intro u hu
  by_cases eq : u = a
  · exact ⟨b,eq.symm ▸ hab⟩
  have hc := ((K.connectedComponentMk a).mem_supp_iff u).mp hu
  have hr : K.Reachable u a := ConnectedComponent.eq.mp hc
  obtain ⟨p⟩ := hr
  cases p with
  | nil => exact (eq rfl).elim
  | cons step _ => exact ⟨_,step⟩

def pieces (h : Layers G L) : Set G.Subgraph :=
  {D | ∃ (i : I) (C : (L i).ConnectedComponent),
    (∀ u ∈ C.supp, ∃ v, (L i).Adj u v) ∧ D = piece h i C}

theorem count_pieces [Fintype V] [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 3)
    (h : Layers G L) {u v : V} (huv : G.Adj u v) :
    {D ∈ pieces h | s(u,v) ∈ D.edgeSet}.ncard = 2 := by
  let A (i : I) := piece h i ((L i).connectedComponentMk u)
  have incl (i : I) (hi : (L i).Adj u v) :
      A i ∈ {D ∈ pieces h | s(u,v) ∈ D.edgeSet} :=
    ⟨⟨i,_,active_of_edge _ hi,rfl⟩,Subgraph.mem_edgeSet.mpr
      ((piece_adj h i _ u v).mpr ⟨rfl,hi⟩)⟩
  obtain ⟨a,b,hab,eq⟩ := Set.ncard_eq_two.mp (h.count u v huv)
  have ha : (L a).Adj u v :=
    show a ∈ {i | (L i).Adj u v} from eq.symm ▸ Set.mem_insert _ _
  have hb : (L b).Adj u v :=
    show b ∈ {i | (L i).Adj u v} from eq.symm ▸ Set.mem_insert_of_mem _ rfl
  have diff : A a ≠ A b := by
    intro bad
    apply separate reg h hab ha
    have same := congrArg (fun D : G.Subgraph => D.neighborSet u) bad
    exact (piece_neighbors h a ((L a).connectedComponentMk u) (u := u) rfl).symm.trans
      (same.trans (piece_neighbors h b ((L b).connectedComponentMk u) (u := u) rfl))
  refine Set.ncard_eq_two.mpr ⟨A a,A b,diff,?_⟩
  ext D
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨i,C,_,rfl⟩,he⟩
    obtain ⟨hu,hi⟩ := (piece_adj h i C u v).mp (Subgraph.mem_edgeSet.mp he)
    have hC := (C.mem_supp_iff u).mp hu
    subst C
    have mem : i ∈ {j | (L j).Adj u v} := hi
    rw [eq,Set.mem_insert_iff,Set.mem_singleton_iff] at mem
    exact mem.imp (congrArg A) (congrArg A)
  · rintro (rfl|rfl)
    · exact incl a ha
    · exact incl b hb

theorem of_layers [Fintype V] [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 3)
    (h : Layers G L) : Covered G := by
  refine ⟨pieces h,?_,?_⟩
  · rintro D ⟨i,C,act,rfl⟩
    exact active_piece h i C act
  · intro e he
    induction e using Sym2.ind with | h u v => exact count_pieces reg h he


theorem noBridge [Fintype V] [DecidableRel G.Adj]
    (two : IsKConnected G 2) (reg : G.IsRegularOfDegree 3) :
    ∀ e ∈ G.edgeSet, ¬ G.IsBridge e := by
  classical
  intro e he
  induction e using Sym2.ind with
  | h u v =>
    have uv : G.Adj u v := he
    have many : 1 < (G.neighborFinset u).card := by
      rw [G.card_neighborFinset_eq_degree,reg u];decide
    obtain ⟨w,hw,wv⟩ := Finset.exists_mem_ne many v
    have uw := G.mem_neighborFinset u w |>.mp hw
    let T : Finset V := {u}
    let K := G.induce ((T : Set V)ᶜ)
    have conn : K.Connected := two.2 T (by simp [T])
    let D := G.deleteEdges {s(u,v)}
    let lift : K →g D := {
      toFun := Subtype.val
      map_rel' := by
        intro a b hab
        apply deleteEdges_adj.mpr
        refine ⟨hab,?_⟩
        intro bad
        have eq : s(a.val,b.val) = s(u,v) := bad
        rcases Sym2.eq_iff.mp eq with h | h
        · exact a.property (by simp [T,h.1])
        · exact b.property (by simp [T,h.2]) }
    have uw' : D.Adj u w := by
      apply deleteEdges_adj.mpr
      refine ⟨uw,?_⟩
      intro bad
      have eq : s(u,w) = s(u,v) := bad
      rcases Sym2.eq_iff.mp eq with h | h
      · exact wv h.2
      · exact uv.ne h.1
    have ww : w ∈ (T : Set V)ᶜ := by simp [T,uw.ne.symm]
    have vv : v ∈ (T : Set V)ᶜ := by simp [T,uv.ne.symm]
    exact fun cut => cut (uw'.reachable.trans ((conn.preconnected ⟨w,ww⟩ ⟨v,vv⟩).map lift))

lemma filterPositions {α : Type} (p : α → Prop) [DecidablePred p] (l : List α) :
    {i : Fin l.length | p (l.get i)}.ncard =
      (l.filter (fun x => decide (p x))).length := by
  rw [← Set.fintypeCard_eq_ncard,← Set.toFinset_card,Set.toFinset_ofPred]
  suffices (∑ i : Fin l.length, if p (l.get i) then (1:ℕ) else 0) =
      (l.filter (fun x => decide (p x))).length by
    simpa only [Finset.sum_boole,Nat.cast_id] using this
  induction l with
  | nil => simp
  | cons a l ih =>
    change (∑ i : Fin (l.length+1), if p ((a :: l).get i) then (1:ℕ) else 0) = _
    rw [Fin.sum_univ_succ,List.filter_cons]
    change (if p a then (1:ℕ) else 0) +
      (∑ i : Fin l.length, if p (l.get i) then (1:ℕ) else 0) = _
    rw [ih]
    by_cases h : p a <;> simp [h,Nat.add_comm]

open Classical in
theorem transfer [Fintype V] [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 3)
    (l : List (Σ v : V, G.Walk v v)) (good : ∀ c ∈ l, c.2.IsCycle)
    (counts : ∀ e ∈ G.edgeSet, (l.filter fun c => decide (e ∈ c.2.edges)).length = 2) :
    Covered G := by
  classical
  let K := fun i : Fin l.length => (l.get i).2.toSubgraph.spanningCoe
  apply of_layers reg (L := K)
  constructor
  · intro i u v huv
    exact (l.get i).2.toSubgraph.adj_sub huv
  · intro i u v huv
    exact (good _ (l.get_mem i)).isCycles_spanningCoe_toSubgraph ⟨v,huv⟩
  · intro u v huv
    have eq : {i | (K i).Adj u v} = {i : Fin l.length | s(u,v) ∈ (l.get i).2.edges} := by
      ext i
      exact Walk.adj_toSubgraph_iff_mem_edges
    rw [eq]
    exact (filterPositions (fun c : (Σ v : V, G.Walk v v) => s(u,v) ∈ c.2.edges) l).trans
      (counts _ huv)

end LocalCover

theorem OMA.solution : OMA.R_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs_R1.H1 := by
  classical
  intro V inst G dec _ _ conn reg
  obtain ⟨l,hl,cov⟩ := OMA.X_wp_cycle_double_cover_conjecture.cdc G
    (LocalCover.noBridge conn reg)
  exact LocalCover.transfer reg l hl cov
