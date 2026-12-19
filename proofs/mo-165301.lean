import OMAStatements.S_mo_165301
import Mathlib

open scoped IsMulCommutative

namespace MathLab.Coclass

theorem commutator_and_powers_le_frattini {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hpGroup : IsPGroup p G) :
    commutator G ⊔ Subgroup.closure (Set.range fun g : G => g ^ p) ≤ frattini G := by
  rw [frattini, Order.radical, le_iInf_iff]
  intro H
  rw [le_iInf_iff]
  intro hH
  haveI : Group.IsNilpotent G := hpGroup.isNilpotent
  haveI : H.Normal := Subgroup.NormalizerCondition.normal_of_coatom H
    Group.normalizerCondition_of_isNilpotent hH
  let q := QuotientGroup.mk' H
  have hsurj : Function.Surjective q := QuotientGroup.mk'_surjective H
  have hker : q.ker = H := QuotientGroup.ker_mk' H
  have hall (L : Subgroup (G ⧸ H)) : L = ⊥ ∨ L = ⊤ := by
    have hle : H ≤ L.comap q := by
      simpa only [hker] using MonoidHom.ker_le_comap q L
    rcases eq_or_lt_of_le hle with he | hlt
    · left
      apply Subgroup.comap_injective hsurj
      simpa only [MonoidHom.comap_bot, hker] using he.symm
    · right
      apply Subgroup.comap_injective hsurj
      simpa only [Subgroup.comap_top] using hH.2 _ hlt
  haveI : Nontrivial (G ⧸ H) := QuotientGroup.nontrivial_iff.mpr hH.1
  haveI : IsSimpleGroup (G ⧸ H) := ⟨fun L _ => hall L⟩
  have hpQ : IsPGroup p (G ⧸ H) := hpGroup.to_quotient H
  haveI : IsMulCommutative (G ⧸ H) := by
    have hcen : Subgroup.center (G ⧸ H) = ⊤ :=
      (hall _).resolve_left (ne_of_gt hpQ.bot_lt_center)
    exact Subgroup.center_eq_top_iff.mp hcen
  have hprime : (Nat.card (G ⧸ H)).Prime := Group.is_simple_iff_prime_card.mp inferInstance
  have hcard : Nat.card (G ⧸ H) = p := by
    rcases hpQ.card_eq_or_dvd with he | hd
    · exact False.elim (hprime.ne_one he)
    · exact (Nat.dvd_prime hprime |>.mp hd).resolve_left (Fact.out : p.Prime).ne_one |>.symm
  apply sup_le
  · exact Subgroup.Normal.quotient_commutative_iff_commutator_le.mp inferInstance
  · rw [Subgroup.closure_le]
    rintro _ ⟨g, rfl⟩
    have hg : g ^ p ∈ q.ker := by
      rw [MonoidHom.mem_ker, map_pow, ← hcard]
      exact pow_card_eq_one'
    change g ^ p ∈ H
    simpa only [hker] using hg


end MathLab.Coclass

open scoped commutatorElement IsMulCommutative

namespace MathLab.Coclass

universe u

abbrev F := ZMod 3
abbrev V := F × F × F × F
abbrev K := ZMod 9

def coefficient (k : K) (i : ℕ) : F := (k.val.choose i : F)

private theorem coefficient_laws (k l : K) :
    coefficient (k + l) 1 = coefficient k 1 + coefficient l 1 ∧
    coefficient (k + l) 2 =
      coefficient k 2 + coefficient k 1 * coefficient l 1 + coefficient l 2 ∧
    coefficient (k + l) 3 = coefficient k 3 + coefficient k 2 * coefficient l 1 +
      coefficient k 1 * coefficient l 2 + coefficient l 3 := by
  revert k l
  decide

def action (k : K) (v : V) : V :=
  (v.1,
   v.2.1 + coefficient k 1 * v.1,
   v.2.2.1 + coefficient k 1 * v.2.1 + coefficient k 2 * v.1,
   v.2.2.2 + coefficient k 1 * v.2.2.1 + coefficient k 2 * v.2.1 + coefficient k 3 * v.1)

theorem action_zero (v : V) : action 0 v = v := by
  have h1 : coefficient 0 1 = 0 := by decide
  have h2 : coefficient 0 2 = 0 := by decide
  have h3 : coefficient 0 3 = 0 := by decide
  ext <;> simp [action, h1, h2, h3]

theorem action_zero_vec (k : K) : action k 0 = 0 := by
  ext <;> simp [action]

theorem action_add_vector (k : K) (v w : V) : action k (v + w) = action k v + action k w := by
  ext <;> simp only [action, Prod.fst_add, Prod.snd_add] <;> ring

theorem action_comp (k l : K) (v : V) : action (k + l) v = action k (action l v) := by
  obtain ⟨h₁, h₂, h₃⟩ := coefficient_laws k l
  ext <;> simp only [action, h₁, h₂, h₃] <;> ring

structure G : Type u where
  vector : V
  phase : K
  deriving DecidableEq

instance : Group G where
  one := ⟨0, 0⟩
  mul x y := ⟨x.1 + action x.2 y.1, x.2 + y.2⟩
  inv x := ⟨action (-x.2) (-x.1), -x.2⟩
  mul_assoc x y z := by
    change (⟨(x.1 + action x.2 y.1) + action (x.2 + y.2) z.1, (x.2 + y.2) + z.2⟩ : G) =
      ⟨x.1 + action x.2 (y.1 + action y.2 z.1), x.2 + (y.2 + z.2)⟩
    rw [action_comp, action_add_vector, add_assoc, add_assoc]
  one_mul x := by
    change ⟨0 + action 0 x.1, 0 + x.2⟩ = x
    simp only [action_zero, zero_add]
  mul_one x := by
    change ⟨x.1 + action x.2 0, x.2 + 0⟩ = x
    simp only [action_zero_vec, add_zero]
  inv_mul_cancel x := by
    change (⟨action (-x.2) (-x.1) + action (-x.2) x.1, -x.2 + x.2⟩ : G) = ⟨0, 0⟩
    rw [← action_add_vector, neg_add_cancel, action_zero_vec, neg_add_cancel]

def coordinateEquiv : (V × K) ≃ G where
  toFun x := ⟨x.1, x.2⟩
  invFun x := (x.1, x.2)
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype G := Fintype.ofEquiv (V × K) coordinateEquiv

theorem order : Nat.card G = 729 := by
  rw [← Nat.card_congr coordinateEquiv]
  rw [Nat.card_eq_fintype_card]
  rw [Fintype.card_prod]
  simp [V, F, K]

def exponent : G →* Multiplicative K where
  toFun g := Multiplicative.ofAdd g.2
  map_one' := rfl
  map_mul' _ _ := rfl

def witness : G := ⟨0, 3⟩

theorem witness_cube : witness ^ 3 = 1 := by decide

def a : G := ⟨0, 1⟩
def b : G := ⟨(1, 0, 0, 0), 0⟩
def b2 : G := ⟨(0, 1, 0, 0), 0⟩
def b3 : G := ⟨(0, 0, 1, 0), 0⟩
def b4 : G := ⟨(0, 0, 0, 1), 0⟩

private theorem comm_a_b : ⁅a, b⁆ = b2 := by decide
private theorem comm_a_b2 : ⁅a, b2⁆ = b3 := by decide
private theorem comm_a_b3 : ⁅a, b3⁆ = b4 := by decide

private theorem reconstruct (g : G) :
    b ^ g.1.1.val * b2 ^ g.1.2.1.val * b3 ^ g.1.2.2.1.val * b4 ^ g.1.2.2.2.val * a ^ g.2.val = g := by
  revert g
  set_option maxRecDepth 10000 in
  set_option maxHeartbeats 3000000 in
  decide

theorem generated : Subgroup.closure ({a, b} : Set G) = ⊤ := by
  let H := Subgroup.closure ({a, b} : Set G)
  have ha : a ∈ H := Subgroup.subset_closure (by simp)
  have hb : b ∈ H := Subgroup.subset_closure (by simp)
  have closed (x y : G) (hx : x ∈ H) (hy : y ∈ H) : ⁅x, y⁆ ∈ H := by
    exact H.mul_mem (H.mul_mem (H.mul_mem hx hy) (H.inv_mem hx)) (H.inv_mem hy)
  have hb2 : b2 ∈ H := comm_a_b ▸ closed a b ha hb
  have hb3 : b3 ∈ H := comm_a_b2 ▸ closed a b2 ha hb2
  have hb4 : b4 ∈ H := comm_a_b3 ▸ closed a b3 ha hb3
  apply top_unique
  intro g _
  change g ∈ H
  rw [← reconstruct g]
  exact H.mul_mem
    (H.mul_mem (H.mul_mem (H.mul_mem (H.pow_mem hb _) (H.pow_mem hb2 _))
      (H.pow_mem hb3 _)) (H.pow_mem hb4 _))
    (H.pow_mem ha _)

private theorem central_step (N : Subgroup G) [N.Normal] (g : G) :
    (∀ h : G, ⁅g, h⁆ ∈ N) ↔ ⁅g, a⁆ ∈ N ∧ ⁅g, b⁆ ∈ N := by
  refine ⟨fun h => ⟨h a, h b⟩, ?_⟩
  intro hg h
  let q := QuotientGroup.mk' N
  let C := (Subgroup.centralizer ({q g} : Set (G ⧸ N))).comap q
  have hmem (x : G) : x ∈ C ↔ ⁅g, x⁆ ∈ N := by
    change q x ∈ Subgroup.centralizer ({q g} : Set (G ⧸ N)) ↔ ⁅g, x⁆ ∈ N
    rw [Subgroup.mem_centralizer_singleton_iff]
    have he : ⁅q g, q x⁆ = 1 ↔ ⁅g, x⁆ ∈ N := by
      rw [← map_commutatorElement]
      exact QuotientGroup.eq_one_iff _
    exact ⟨fun h => he.mp (commutatorElement_eq_one_iff_mul_comm.mpr h.symm),
      fun h => (commutatorElement_eq_one_iff_mul_comm.mp (he.mpr h)).symm⟩
  have hle : Subgroup.closure ({a, b} : Set G) ≤ C := by
    rw [Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact (hmem _).2 hg.1
    · exact (hmem _).2 hg.2
  rw [generated] at hle
  exact (hmem h).1 (hle (Subgroup.mem_top h))

def upperCode (i : Fin 5) (g : G) : Prop :=
  match i.val with
  | 0 => g = 1
  | 1 => g.2 = 0 ∧ g.1.1 = 0 ∧ g.1.2.1 = 0 ∧ g.1.2.2.1 = 0
  | 2 => coefficient g.2 1 = 0 ∧ g.1.1 = 0 ∧ g.1.2.1 = 0
  | 3 => coefficient g.2 1 = 0 ∧ g.1.1 = 0
  | _ => True

instance (i : Fin 5) (g : G) : Decidable (upperCode i g) := by
  unfold upperCode
  split <;> infer_instance

private theorem check1 (g : G) :
    upperCode 0 ⁅g, a⁆ ∧ upperCode 0 ⁅g, b⁆ ↔ upperCode 1 g := by
  revert g
  set_option maxRecDepth 12000 in
  set_option maxHeartbeats 3000000 in
  decide

private theorem check2 (g : G) :
    upperCode 1 ⁅g, a⁆ ∧ upperCode 1 ⁅g, b⁆ ↔ upperCode 2 g := by
  revert g
  set_option maxRecDepth 12000 in
  set_option maxHeartbeats 3000000 in
  decide

private theorem check3 (g : G) :
    upperCode 2 ⁅g, a⁆ ∧ upperCode 2 ⁅g, b⁆ ↔ upperCode 3 g := by
  revert g
  set_option maxRecDepth 12000 in
  set_option maxHeartbeats 3000000 in
  decide

private theorem check4 (g : G) :
    upperCode 3 ⁅g, a⁆ ∧ upperCode 3 ⁅g, b⁆ ↔ upperCode 4 g := by
  revert g
  set_option maxRecDepth 12000 in
  set_option maxHeartbeats 3000000 in
  decide

theorem upperCode_exact (i : Fin 5) (g : G) :
    g ∈ Subgroup.upperCentralSeries G i.val ↔ upperCode i g := by
  have h0 (x : G) : x ∈ Subgroup.upperCentralSeries G 0 ↔ upperCode 0 x := Iff.rfl
  have h1 (x : G) : x ∈ Subgroup.upperCentralSeries G 1 ↔ upperCode 1 x := by
    rw [Subgroup.mem_upperCentralSeries_succ_iff, central_step, h0, h0]
    exact check1 x
  have h2 (x : G) : x ∈ Subgroup.upperCentralSeries G 2 ↔ upperCode 2 x := by
    rw [Subgroup.mem_upperCentralSeries_succ_iff, central_step, h1, h1]
    exact check2 x
  have h3 (x : G) : x ∈ Subgroup.upperCentralSeries G 3 ↔ upperCode 3 x := by
    rw [Subgroup.mem_upperCentralSeries_succ_iff, central_step, h2, h2]
    exact check3 x
  have h4 (x : G) : x ∈ Subgroup.upperCentralSeries G 4 ↔ upperCode 4 x := by
    rw [Subgroup.mem_upperCentralSeries_succ_iff, central_step, h3, h3]
    exact check4 x
  fin_cases i
  · exact h0 g
  · exact h1 g
  · exact h2 g
  · exact h3 g
  · exact h4 g

theorem witness_in_upper_two : witness ∈ Subgroup.upperCentralSeries G 2 :=
  (upperCode_exact 2 witness).2 (by decide)

theorem class_eq_four : Group.nilpotencyClass G.{u} = 4 := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp : IsPGroup 3 G.{u} := IsPGroup.of_card (n := 6) order
  haveI := hp.isNilpotent
  have htop : Subgroup.upperCentralSeries G.{u} 4 = ⊤ := by
    apply top_unique
    intro g _
    exact (upperCode_exact 4 g).2 trivial
  have hproper : Subgroup.upperCentralSeries G.{u} 3 ≠ ⊤ := by
    intro he
    have h : b ∈ Subgroup.upperCentralSeries G 3 := he ▸ Subgroup.mem_top b
    exact (by decide : ¬ upperCode 3 b.{u}) ((upperCode_exact 3 b).1 h)
  have hle := Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp htop
  have hnle := mt Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr hproper
  omega

theorem rank_two : Group.rank G.{u} = 2 := by
  classical
  have hne : a.{u} ≠ b := by decide
  have hle : Group.rank G.{u} ≤ 2 := by
    have hs : Subgroup.closure (↑({a, b} : Finset G.{u}) : Set G.{u}) = ⊤ := by
      simpa using generated
    simpa [hne] using Group.rank_le hs
  have hNoncomm : a.{u} * b ≠ b * a := by decide
  by_contra! hneRank
  obtain ⟨s, hs, hgen⟩ := Group.rank_spec G.{u}
  have hsSmall : s.card = 0 ∨ s.card = 1 := by omega
  rcases hsSmall with hs0 | hs1
  · have he : s = ∅ := Finset.card_eq_zero.mp hs0
    have hbot : (⊥ : Subgroup G.{u}) = ⊤ := by simpa [he] using hgen
    have hm : a ∈ (⊥ : Subgroup G.{u}) := hbot ▸ Subgroup.mem_top a
    exact (by decide : a.{u} ≠ 1) (Subgroup.mem_bot.mp hm)
  · obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp hs1
    have hcyc : IsCyclic G.{u} := isCyclic_iff_exists_zpowers_eq_top.mpr
      ⟨g, by simpa [Subgroup.zpowers_eq_closure] using hgen⟩
    letI := hcyc
    exact hNoncomm (mul_comm a b)

theorem commutator_le_exponent_ker : commutator G ≤ exponent.ker := by
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  simp only [MonoidHom.mem_ker, map_commutatorElement]
  exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)

private theorem exponent_zero_cube (g : G) : g.2 = 0 → g ^ 3 = 1 := by
  revert g
  set_option maxRecDepth 12000 in
  set_option maxHeartbeats 3000000 in
  decide

theorem not_hall_regular :
    ¬ (∀ x y : G, ∃ z ∈ ⁅Subgroup.closure ({x, y} : Set G), Subgroup.closure ({x, y} : Set G)⁆,
      x ^ 3 * y ^ 3 = (x * y) ^ 3 * z ^ 3) := by
  intro h
  obtain ⟨z, hz, hEq⟩ := h b a
  have hk : exponent z = 1 :=
    commutator_le_exponent_ker (Subgroup.commutator_mono le_top le_top hz)
  have hZ : z ^ 3 = 1 := exponent_zero_cube z hk
  rw [hZ, mul_one] at hEq
  exact (by decide : b ^ 3 * a ^ 3 ≠ (b * a) ^ 3) hEq

def powerConstraint : Subgroup G where
  carrier := {g | g.1.1 = 0 ∧ g.1.2.1 = 0}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    change x.1.1 + y.1.1 = 0 ∧
      x.1.2.1 + (y.1.2.1 + coefficient x.2 1 * y.1.1) = 0
    simp [hx1, hx2, hy1, hy2]
  inv_mem' := by
    rintro x ⟨hx1, hx2⟩
    change -x.1.1 = 0 ∧ -x.1.2.1 + coefficient (-x.2) 1 * -x.1.1 = 0
    simp [hx1, hx2]

instance (g : G) : Decidable (g ∈ powerConstraint) :=
  inferInstanceAs (Decidable (g.1.1 = 0 ∧ g.1.2.1 = 0))

private theorem cube_in_constraint (g : G) : g ^ 3 ∈ powerConstraint := by
  revert g
  set_option maxRecDepth 12000 in
  set_option maxHeartbeats 3000000 in
  decide

theorem not_powerful :
    ¬ commutator G ≤ Subgroup.closure (Set.range fun g : G => g ^ 3) := by
  intro h
  have hc : commutator G ≤ powerConstraint := by
    apply h.trans
    rw [Subgroup.closure_le]
    rintro _ ⟨g, rfl⟩
    exact cube_in_constraint g
  have hb2 : b2 ∈ commutator G := by
    rw [← comm_a_b]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  exact (by decide : b2 ∉ powerConstraint) (hc hb2)

theorem witness_outside_lower_three :
    witness ∉ (⊤ : Subgroup G).lowerCentralSeries 2 := by
  have hincl : (⊤ : Subgroup G).lowerCentralSeries 2 ≤ exponent.ker := by
    apply le_trans ?_ commutator_le_exponent_ker
    exact Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup G) (by decide : 1 ≤ 2)
  intro hw
  have hx : exponent witness = 1 := hincl hw
  exact (by decide : exponent witness ≠ 1) hx

def firstCoord : G →* Multiplicative F where
  toFun g := Multiplicative.ofAdd g.1.1
  map_one' := rfl
  map_mul' _ _ := rfl

def levelMod : G →* Multiplicative F where
  toFun g := Multiplicative.ofAdd (coefficient g.2 1)
  map_one' := rfl
  map_mul' g h := (coefficient_laws g.2 h.2).1

private theorem first_surjective : Function.Surjective firstCoord := by
  intro r
  exact ⟨⟨(r.toAdd, 0, 0, 0), 0⟩, rfl⟩

private theorem level_surjective : Function.Surjective levelMod := by
  intro r
  have h : coefficient ((r.toAdd.val : ℕ) : K) 1 = r.toAdd := by
    generalize r.toAdd = x
    revert x
    decide
  exact ⟨⟨0, ((r.toAdd.val : ℕ) : K)⟩, h⟩

private theorem frattini_le_ker (f : G →* Multiplicative F) (h : Function.Surjective f) :
    frattini G ≤ f.ker := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  haveI : IsSimpleGroup (Multiplicative F) := isSimpleGroup_of_prime_card (p := 3) (by
    change Nat.card (ZMod 3) = 3
    simp [Nat.card_eq_fintype_card])
  have hCoatom : IsCoatom (⊥ : Subgroup (Multiplicative F)) := isCoatom_bot
  have h' := frattini_le_coatom (Subgroup.isCoatom_comap_of_surjective h hCoatom)
  simpa only [MonoidHom.comap_bot] using h'

private theorem reduced_a (k : K) :
    coefficient k 1 = 0 → a ^ k.val = witness ^ (k.val / 3) := by
  revert k
  decide

theorem frattini_exact (g : G.{u}) : g ∈ frattini G.{u} ↔ upperCode 3 g := by
  constructor
  · exact fun hg => ⟨frattini_le_ker levelMod level_surjective hg,
      frattini_le_ker firstCoord first_surjective hg⟩
  · rintro ⟨hk, hv⟩
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hp := IsPGroup.of_card (p := 3) (n := 6) order
    have hin := commutator_and_powers_le_frattini hp
    have hDerived : commutator G ≤ frattini G := le_sup_left.trans hin
    have hPowers : Subgroup.closure (Set.range fun g : G => g ^ 3) ≤ frattini G :=
      le_sup_right.trans hin
    have H (x y : G) : ⁅x, y⁆ ∈ frattini G :=
      hDerived (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
    have hb2 : b2 ∈ frattini G := comm_a_b ▸ H a b
    have hb3 : b3 ∈ frattini G := comm_a_b2 ▸ H a b2
    have hb4 : b4 ∈ frattini G := comm_a_b3 ▸ H a b3
    have hw : witness ∈ frattini G := by
      have he : a.{u} ^ 3 = witness := by decide
      exact he ▸ hPowers (Subgroup.subset_closure ⟨a, rfl⟩)
    have hReconstruct := reconstruct g
    rw [hv, ZMod.val_zero, pow_zero, one_mul, reduced_a _ hk] at hReconstruct
    exact hReconstruct ▸ (frattini G).mul_mem
      ((frattini G).mul_mem
        ((frattini G).mul_mem ((frattini G).pow_mem hb2 _) ((frattini G).pow_mem hb3 _))
        ((frattini G).pow_mem hb4 _)) ((frattini G).pow_mem hw _)

private theorem coeff_two_zero (k : K) :
    coefficient k 1 = 0 → coefficient k 2 = 0 := by
  revert k
  decide

private theorem action_trivial_on_frattini_vector (k : K) (v : V)
    (hk : coefficient k 1 = 0) (hv : v.1 = 0) : action k v = v := by
  have hc := coeff_two_zero k hk
  ext <;> simp [action, hk, hc, hv]

theorem frattini_comm (x y : G) (hx : x ∈ frattini G) (hy : y ∈ frattini G) :
    x * y = y * x := by
  obtain ⟨hx1, hx2⟩ := (frattini_exact x).mp hx
  obtain ⟨hy1, hy2⟩ := (frattini_exact y).mp hy
  change (⟨x.1 + action x.2 y.1, x.2 + y.2⟩ : G) = ⟨y.1 + action y.2 x.1, y.2 + x.2⟩
  rw [action_trivial_on_frattini_vector _ _ hx1 hy2,
      action_trivial_on_frattini_vector _ _ hy1 hx2, add_comm x.1 y.1, add_comm x.2 y.2]

private theorem centralizer_constraint (g : G) :
    g * b2 = b2 * g → g * witness = witness * g → upperCode 3 g := by
  revert g
  set_option maxRecDepth 12000 in
  set_option maxHeartbeats 3000000 in
  decide

theorem frattini_centralizer :
    Subgroup.centralizer (((Subgroup.center (frattini G.{u})).map (frattini G.{u}).subtype :
      Subgroup G.{u}) : Set G.{u}) = frattini G.{u} := by
  have hCenter : (Subgroup.center (frattini G)).map (frattini G).subtype = frattini G := by
    ext g
    constructor
    · rintro ⟨x, _, rfl⟩
      exact x.property
    · intro hg
      refine ⟨⟨g, hg⟩, Subgroup.mem_center_iff.mpr ?_, rfl⟩
      intro h
      apply Subtype.ext
      exact frattini_comm h.val g h.property hg
  rw [hCenter]
  ext g
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro h
    apply (frattini_exact g).2
    have hb : b2 ∈ frattini G.{u} := (frattini_exact b2.{u}).2 (by decide)
    have hw : witness ∈ frattini G.{u} := (frattini_exact witness.{u}).2 (by decide)
    exact centralizer_constraint g (h b2 hb).symm (h witness hw).symm
  · intro hg x hx
    exact frattini_comm x g hx hg

private def highDigit (k : K) : F := (k.val / 3 : ℕ)

private theorem high_add (k l : K) :
    coefficient k 1 = 0 → coefficient l 1 = 0 → highDigit (k + l) = highDigit k + highDigit l := by
  revert k l
  decide

private theorem high_eq_zero (k : K) :
    coefficient k 1 = 0 → (highDigit k = 0 ↔ k = 0) := by
  revert k
  decide

private abbrev U2 := Subgroup.upperCentralSeries G 2

private def upperCoords : U2 →* (Multiplicative F × Multiplicative F) where
  toFun g := (Multiplicative.ofAdd g.val.1.2.2.1, Multiplicative.ofAdd (highDigit g.val.2))
  map_one' := rfl
  map_mul' g h := by
    obtain ⟨hg, _, _⟩ := (upperCode_exact 2 g.val).1 g.property
    obtain ⟨hh, hh1, hh2⟩ := (upperCode_exact 2 h.val).1 h.property
    apply Prod.ext
    · change g.val.1.2.2.1 +
          (h.val.1.2.2.1 + coefficient g.val.2 1 * h.val.1.2.1 +
            coefficient g.val.2 2 * h.val.1.1) =
        g.val.1.2.2.1 + h.val.1.2.2.1
      simp [hh1, hh2]
    · exact high_add _ _ hg hh

private theorem upperCoords_surjective : Function.Surjective upperCoords := by
  intro y
  let k : K := (3 * y.2.toAdd.val : ℕ)
  have hDigit (z : F) : coefficient (↑(3 * z.val : ℕ) : K) 1 = 0 ∧
      highDigit (↑(3 * z.val : ℕ) : K) = z := by
    revert z
    decide
  let g : G := ⟨(0, 0, y.1.toAdd, 0), k⟩
  have hm : g ∈ U2 := (upperCode_exact 2 g).2 ⟨(hDigit _).1, rfl, rfl⟩
  refine ⟨⟨g, hm⟩, ?_⟩
  apply Prod.ext
  · rfl
  · exact (hDigit _).2

theorem upper_quotient :
    Nonempty ((U2.map (QuotientGroup.mk' (Subgroup.center G))) ≃*
      (Multiplicative F × Multiplicative F)) := by
  let q := QuotientGroup.mk' (Subgroup.center G)
  let q2 := q.comp U2.subtype
  have hRange : q2.range = U2.map q := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hKer : q2.ker = upperCoords.ker := by
    ext x
    obtain ⟨hk, hv1, hv2⟩ := (upperCode_exact 2 x.val).1 x.property
    change (x.val : G ⧸ Subgroup.center G) = 1 ↔
      upperCoords x = 1
    rw [QuotientGroup.eq_one_iff, ← Subgroup.upperCentralSeries_one G]
    rw [show (x.val ∈ Subgroup.upperCentralSeries G 1) ↔ upperCode 1 x.val from upperCode_exact 1 x.val]
    change x.val.2 = 0 ∧ x.val.1.1 = 0 ∧ x.val.1.2.1 = 0 ∧ x.val.1.2.2.1 = 0 ↔
      ((Multiplicative.ofAdd x.val.1.2.2.1, Multiplicative.ofAdd (highDigit x.val.2)) :
        Multiplicative F × Multiplicative F) = (1, 1)
    rw [Prod.mk.injEq]
    change _ ↔ x.val.1.2.2.1 = 0 ∧ highDigit x.val.2 = 0
    rw [high_eq_zero _ hk]
    simp [hv1, hv2, and_comm]
  exact ⟨(MulEquiv.subgroupCongr hRange.symm).trans
    ((QuotientGroup.quotientKerEquivRange q2).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq hKer).trans
        (QuotientGroup.quotientKerEquivOfSurjective upperCoords upperCoords_surjective)))⟩


end MathLab.Coclass

open MathLab.Coclass

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_165301.main) := by
  intro h
  have hCl : Group.nilpotencyClass G + 2 = 6 := by rw [class_eq_four]
  have hOrder : Nat.card G = 3 ^ 6 := order
  have hc := @h 3 6 (by decide) (by decide) G inferInstance inferInstance hOrder rank_two hCl
    not_hall_regular not_powerful frattini_centralizer upper_quotient
  exact witness_outside_lower_three (hc.1 (Subgroup.subset_closure ⟨witness_in_upper_two, witness_cube⟩))
