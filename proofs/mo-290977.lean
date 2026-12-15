import OMAStatements.S_mo_290977
import Mathlib

-- Problem: mo-290977
-- Upstream: https://mathoverflow.net/questions/290977
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_290977
namespace OMA.Aux_mo_290977

variable {n k m : ℕ} {R : Type*} [Ring R] {G : FinGroup n}

lemma fs (f : Fin m → R) : finSum f = ∑ i, f i := by
  induction m with
  | zero => simp [finSum]
  | succ m ih => rw [finSum, ih, Fin.sum_univ_castSucc f]

def ins (a : Fin n) (x : Fin m → Fin n) : Fin (m+1) → Fin n :=
  Fin.cons a x

lemma front (a : Fin n) (x : Fin (k+2) → Fin n) (f : HomogCochain n (k+1) R) :
    diff f (ins a x) = f x - diff (fun y => f (ins a y)) x := by
  have hz : face 0 (ins a x) = x := by
    funext i
    simp [face, ins]
  have hs (j : Fin (k+2)) : face j.succ (ins a x) = ins a (face j x) := by
    funext i
    cases i using Fin.cases with
    | zero => simp [face, ins]
    | succ i =>
      by_cases h : i.val < j.val <;> simp [face, ins, h]
  unfold diff altFinSum
  rw [fs, fs, Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [Fin.val_zero, Nat.zero_mod, ↓reduceIte, hz, hs, Fin.val_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> first | omega | simp

def D (n k : ℕ) (R : Type*) [Ring R] :
    HomogCochain n k R →+ HomogCochain n (k+1) R where
  toFun := diff
  map_zero' := by ext; simp [diff, altFinSum, fs]
  map_add' f g := by
    funext x
    simp only [Pi.add_apply, diff, altFinSum, fs, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp [add_comm]

lemma d0 (b : HomogCochain n 0 R) (x : Fin 2 → Fin n) :
    diff b x = b (fun _ => x 1) - b (fun _ => x 0) := by
  have e (i : Fin 1) : i = 0 := Subsingleton.elim _ _
  have h (y : Fin 1 → Fin n) : y = fun _ => y 0 := by
    funext i
    rw [e i]
  rw [diff, altFinSum, finSum, finSum, finSum, zero_add]
  rw [h (face _ x), h (face (Fin.last 1) x), sub_eq_add_neg]
  rfl

lemma sq (f : HomogCochain n k R) : diff (diff f) = fun _ => 0 := by
  induction k with
  | zero =>
    funext x
    rw [diff, altFinSum, finSum, finSum, finSum, finSum, zero_add]
    simp only [d0]
    change (f (fun _ => x 2) - f (fun _ => x 1)) +
      -(f (fun _ => x 2) - f (fun _ => x 0)) +
      (f (fun _ => x 1) - f (fun _ => x 0)) = 0
    abel
  | succ k ih =>
    funext x
    have aux (a : Fin n) (y : Fin (k+3) → Fin n) : diff (diff f) (ins a y) = 0 := by
      rw [front]
      have h : (fun z => diff f (ins a z)) = f - diff (fun t => f (ins a t)) :=
        funext fun z => front a z f
      rw [h, show diff (f - diff (fun t => f (ins a t))) =
        diff f - diff (diff (fun t => f (ins a t))) from map_sub (D n (k+1) R) _ _, ih]
      simp
    have e : ins (x 0) (fun i => x i.succ) = x := by
      funext i
      cases i using Fin.cases <;> simp [ins]
    exact e ▸ aux (x 0) (fun i => x i.succ)

def A (act : GAction G R) (g : Fin n) : R →+ R where
  toFun := act.smul g
  map_zero' := act.smul_zero g
  map_add' := act.smul_add g

lemma equivD {act : GAction G R} {f : HomogCochain n k R} (hf : IsEquiv act f) :
    IsEquiv act (diff f) := by
  intro g x
  unfold diff altFinSum
  rw [fs, fs]
  change _ = A act g _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  split
  · exact hf g (face i x)
  · rw [map_neg]
    exact congrArg Neg.neg (hf g (face i x))

lemma avg (act : GAction G R) (u : R) (hu : ∀ g, act.smul g u = u)
    (g : Fin n) (v w : Fin n → R) (h : ∀ i, w (G.mul g i) = act.smul g (v i)) :
    act.smul g (u * ∑ i, v i) = u * ∑ i, w i := by
  have inj : Function.Injective (G.mul g) := by
    intro i j e
    have t := congrArg (G.mul (G.inv g)) e
    simpa only [← G.mul_assoc, G.mul_left_inv, G.one_mul] using t
  let e := Equiv.ofBijective (G.mul g)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, rfl⟩)
  rw [act.smul_ring_mul, hu, ← Equiv.sum_comp e w]
  congr 1
  change A act g _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => (h i).symm

lemma scale (u : R) (f : HomogCochain n k R) (x : Fin (k+2) → Fin n) :
    diff (fun y => u * f y) x = u * diff f x := by
  simp only [diff, altFinSum, fs, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

lemma cancel (u : R) (hu : u * (n : R) = 1) (r : R) :
    u * (∑ _i : Fin n, r) = r := by
  simp [nsmul_eq_mul, ← mul_assoc, hu]

lemma tame (act : GAction G R) (u : R) (hu : u * (n : R) = 1)
    (hi : ∀ g, act.smul g u = u) (f : HomogCochain n (k+1) R)
    (hf : IsEquiv act f) (hc : diff f = fun _ => 0) :
    ∃ h : HomogCochain n k R, IsEquiv act h ∧ diff h = f := by
  let v : Fin n → HomogCochain n k R := fun a y => f (ins a y)
  refine ⟨fun y => u * (∑ a, v a) y, ?_, ?_⟩
  · intro g x
    simp only [Finset.sum_apply]
    symm
    apply avg act u hi
    intro i
    rw [← hf]
    apply congrArg f
    funext j
    cases j using Fin.cases <;> simp [ins]
  · have hv (a : Fin n) : D n k R (v a) = f := by
      funext y
      have t := front a y f
      rw [hc] at t
      exact (sub_eq_zero.mp t.symm).symm
    funext x
    rw [scale]
    change u * D n k R (∑ a, v a) x = f x
    simp only [map_sum, Finset.sum_apply, hv]
    exact cancel u hu _


lemma pair (b : HomogCochain n 0 R) (a c : Fin n) :
    diff b ![a,c] = b (fun _ => c) - b (fun _ => a) := d0 b _

lemma degree (act : GAction G R) (f : HomogCochain n 0 R) :
    (IsEquiv act f ∧ diff f = fun _ => 0) ↔
      ∃ r : R, (∀ g, act.smul g r = r) ∧ f = fun _ => r := by
  constructor
  · rintro ⟨he, hd⟩
    have hc (x : Fin 1 → Fin n) : f x = f (fun _ => G.one) := by
      have t := pair f G.one (x 0)
      rw [hd] at t
      have ex : x = fun _ => x 0 := funext fun i =>
        congrArg x (Subsingleton.elim i 0)
      exact (congrArg f ex).trans (sub_eq_zero.mp t.symm)
    refine ⟨_, fun g => ?_, funext hc⟩
    rw [← he]
    apply hc
  · rintro ⟨r, hr, rfl⟩
    exact ⟨fun g _ => (hr g).symm, funext fun x => (d0 _ x).trans (sub_self r)⟩

lemma grad (v : Fin n → R) :
    diff (fun x : Fin 2 → Fin n => v (x 1) - v (x 0)) = fun _ => 0 := by
  let b : HomogCochain n 0 R := fun x => v (x 0)
  have e : (fun x : Fin 2 → Fin n => v (x 1) - v (x 0)) = diff b :=
    funext fun x => (d0 b x).symm
  rw [e, sq]

lemma obstruction (act : GAction G R) (I : R → Prop)
    (ha : ∀ a b, I a → I b → I (a+b)) (hn : ∀ a, I a → I (-a))
    (r : R) (hr : ∀ g, I (act.smul g r - r)) :
    IsEquiv act (connectingCocycle act r) ∧
    diff (connectingCocycle act r) = (fun _ => 0) ∧
    (∀ x, I (connectingCocycle act r x)) ∧
    ((∃ s : R, I (s - r) ∧ ∀ g, act.smul g s = s) ↔
      ∃ b : HomogCochain n 0 R, IsEquiv act b ∧ (∀ x, I (b x)) ∧
        diff b = connectingCocycle act r) := by
  have subI {a b : R} (h : I a) (j : I b) : I (a-b) := by
    rw [sub_eq_add_neg]
    exact ha _ _ h (hn _ j)
  have sm (g : Fin n) (a b : R) :
      act.smul g (a-b) = act.smul g a - act.smul g b := map_sub (A act g) a b
  refine ⟨?_, grad (fun g => act.smul g r), ?_, ?_⟩
  · intro g x
    simp only [connectingCocycle, act.smul_mul, sm]
  · intro x
    change I (act.smul (x 1) r - act.smul (x 0) r)
    simpa only [sub_sub_sub_cancel_right] using subI (hr (x 1)) (hr (x 0))
  · constructor
    · rintro ⟨s, hs, hfix⟩
      refine ⟨fun x => act.smul (x 0) r - s, ?_, ?_, ?_⟩
      · intro g x
        simp only [sm, hfix, act.smul_mul]
      · intro x
        simpa only [sub_sub_sub_cancel_right] using subI (hr (x 0)) hs
      · funext x
        rw [d0, sub_sub_sub_cancel_right]
        rfl
    · rintro ⟨b, hb, hi, hd⟩
      let z : Fin 1 → Fin n := fun _ => G.one
      refine ⟨r - b z, ?_, ?_⟩
      · rw [sub_right_comm, sub_self, zero_sub]
        exact hn _ (hi z)
      · intro g
        have t := congrFun hd ![G.one, G.mul g G.one]
        rw [pair] at t
        change b (fun _ => G.mul g G.one) - b z =
          act.smul (G.mul g G.one) r - act.smul G.one r at t
        rw [hb g z, act.smul_mul, act.smul_one] at t
        rw [sm]
        calc
          _ = (act.smul g r - r) - act.smul g (b z) + r := by abel
          _ = _ := by rw [← t]; abel


lemma wild (p : ℕ) (hp : 2 ≤ p) (hz : (p : R) = 0) (ho : (1 : R) ≠ 0) :
    let G := cyclicGroup p hp
    let act := trivialAction G R
    ∃ c : HomogCochain p 1 R, IsEquiv act c ∧ diff c = (fun _ => 0) ∧
      ∀ b : HomogCochain p 0 R, IsEquiv act b → diff b ≠ c := by
  let H := cyclicGroup p hp
  let v : Fin p → R := fun i => i.val
  have add (g i : Fin p) : v (H.mul g i) = v g + v i := by
    have t := congrArg (Nat.cast : ℕ → R) (Nat.mod_add_div (g.val + i.val) p)
    simp only [Nat.cast_add, Nat.cast_mul, hz, zero_mul, add_zero] at t
    exact t
  refine ⟨fun x => v (x 1) - v (x 0), ?_, grad v, ?_⟩
  · intro g x
    change v (H.mul g (x 1)) - v (H.mul g (x 0)) = v (x 1) - v (x 0)
    rw [add, add, add_sub_add_left_eq_sub]
  · intro b hb hd
    let z : Fin p := ⟨0, by omega⟩
    let a : Fin p := ⟨1, by omega⟩
    have e : H.mul a z = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
    have h := hb a (fun _ => z)
    change b (fun _ => H.mul a z) = b (fun _ => z) at h
    rw [e] at h
    have t := congrFun hd ![z,a]
    rw [pair, h, sub_self] at t
    change (0 : R) = ((1 : ℕ) : R) - ((0 : ℕ) : R) at t
    exact ho (by simpa using t.symm)

end OMA.Aux_mo_290977

open OMA.Aux_mo_290977

theorem OMA.solution : type_of% @OMA.S_mo_290977.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n R _ G act
    refine ⟨fun _ f => ⟨fun hf => equivD hf, sq f⟩, degree act, ?_⟩
    intro u hu hi r
    unfold reynolds
    rw [fs]
    constructor
    · intro g
      exact avg act u hi g _ _ (fun i => act.smul_mul g i r)
    · intro h
      simp only [h]
      exact cancel u hu r
  · intro n R _ G act u hu hi k f hf hc
    exact tame act u hu hi f hf hc
  · intro n R _ G act I _ ha hn _ r hr
    exact obstruction act I ha hn r hr
  · intro p hp R _ hz ho
    exact wild p hp hz ho
