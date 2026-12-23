import OMAStatements.S_mo_152748
import Mathlib

/-!
Realize a shear and its inverse. Each nonzero coordinate map has
trivial kernel by simplicity. Idempotence and orthogonality force the
identity lift to vanish off the diagonal. Applying the inverse shear
then forces the same vanishing for the shear, a contradiction.
-/

open OMA.S_mo_152748 in
theorem OMA.solution : type_of% @OMA.S_mo_152748.main := by
  intro A B _ _ n hn simple K real ψ hψ _ cross
  rintro ⟨β,starβ,extendsβ,compβ⟩
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have ne : i ≠ j := by intro h; have := congrArg Fin.val h; exact Nat.zero_ne_one this
  let u : V n ≃+ V n := {
    toFun := fun x k => x k + if k = i then x j else 0
    invFun := fun x k => x k - if k = i then x j else 0
    left_inv := by intro x; funext k; simp [Ne.symm ne]
    right_inv := by intro x; funext k; simp [Ne.symm ne]
    map_add' := by
      intro x y
      funext k
      simp only [Pi.add_apply]
      split <;> ring }
  obtain ⟨f,hf,hu⟩ := real u
  obtain ⟨sf,g,sg,gf,fg⟩ := hf
  have af : IsAut f := ⟨sf,g,sg,gf,fg⟩
  have ag : IsAut g := ⟨sg,f,sf,fg,gf⟩
  have sid : StarMap (id : A → A) :=
    ⟨continuous_id,rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
  have aid : IsAut (id : A → A) := ⟨sid,id,sid,rfl,rfl⟩
  have fix : K.src f (singleAt i 1) = singleAt i 1 := by
    rw [hu]
    funext k
    change singleAt i (1 : ℚ) k + (if k = i then singleAt i (1 : ℚ) j else 0) = _
    simp [singleAt, Ne.symm ne]
  have gi : K.src g (singleAt i 1) i = 1 := by
    have e := K.src_comp g f sg sf (singleAt i 1)
    rw [gf, K.src_id, fix] at e
    rw [← e]
    simp [singleAt]
  have fi : K.src f (singleAt j 1) i = 1 := by
    rw [hu]
    change singleAt j (1 : ℚ) i + (if i = i then singleAt j (1 : ℚ) j else 0) = 1
    simp [singleAt, ne]
  have prod (v : Fin n → B) (k : Fin n) (y : B) :
      v * singleAt k y = singleAt k (v k * y) := by
    funext l
    by_cases h : l = k <;> simp [singleAt, h]
  have detect (a : A → A) (ha : IsAut a) (k : Fin n)
      (hk : K.src a (singleAt k 1) i = 1) :
      ¬ (∀ x : B, β a (singleAt k x) i = 0) ∧
      ∀ x : B, β a (singleAt k x) i = 0 → x = 0 := by
    have h := starβ a ha
    have nonzero : ¬ (∀ x : B, β a (singleAt k x) i = 0) := by
      intro z
      have e := K.post (β a) ψ h hψ (singleAt k 1)
      rw [extendsβ a ha, K.pre ψ a hψ ha.1, cross, cross] at e
      have eq := congrFun e i
      rw [hk, K.entry _ h, funext z, K.factor_zero] at eq
      exact one_ne_zero eq
    refine ⟨nonzero, ?_⟩
    intro x hx
    by_contra hnz
    apply nonzero
    let I : Set B := {y | β a (singleAt k y) i = 0}
    have con : Continuous (fun x : B => singleAt k x) := by
      apply continuous_pi
      intro l
      by_cases hl : l = k <;> simp [singleAt, hl, continuous_const, continuous_id']
    have pair (x y : B) : singleAt k (x*y) = singleAt k x * singleAt k y := by
      rw [prod]
      simp [singleAt]
    apply simple I (isClosed_eq ((continuous_apply i).comp (h.cont.comp con)) continuous_const)
      _ _ _ _ _ _ ⟨x,hx,hnz⟩
    · change β a (singleAt k 0) i = 0
      rw [show singleAt k (0 : B) = 0 by ext; simp [singleAt], h.zero]
      rfl
    · intro v hv w hw
      change β a (singleAt k v) i = 0 at hv
      change β a (singleAt k w) i = 0 at hw
      change β a (singleAt k (v-w)) i = 0
      rw [show singleAt k (v-w) = singleAt k v - singleAt k w by
            funext l; by_cases e : l = k <;> simp [singleAt,e], h.sub, Pi.sub_apply, hv, hw, sub_zero]
    · intro c v hv
      change β a (singleAt k v) i = 0 at hv
      change β a (singleAt k (c • v)) i = 0
      rw [show singleAt k (c • v) = c • singleAt k v by
            funext l; by_cases e : l = k <;> simp [singleAt,e], h.scale, Pi.smul_apply, hv, smul_zero]
    · intro v hv
      change β a (singleAt k v) i = 0 at hv
      change β a (singleAt k (star v)) i = 0
      rw [show singleAt k (star v) = star (singleAt k v) by
            funext l; by_cases e : l = k <;> simp [singleAt,e], h.adj, Pi.star_apply, hv, star_zero]
    · intro b v hv
      change β a (singleAt k v) i = 0 at hv
      change β a (singleAt k (b*v)) i = 0
      rw [pair, h.mul, Pi.mul_apply, hv, mul_zero]
    · intro b v hv
      change β a (singleAt k v) i = 0 at hv
      change β a (singleAt k (v*b)) i = 0
      rw [pair, h.mul, Pi.mul_apply, hv, zero_mul]
  have diag := (detect id aid i (by rw [K.src_id]; simp [singleAt])).2
  have vanish (a b : A → A) (ha : IsAut a) (hb : IsAut b)
      (ab : a ∘ b = id) (inj : ∀ x : B, β a (singleAt i x) i = 0 → x = 0)
      (x : B) (hx : β id (singleAt j x) i = 0) : β b (singleAt j x) i = 0 := by
    let v := β b (singleAt j x)
    have z : β a v i = 0 := by
      change (β a ∘ β b) (singleAt j x) i = 0
      rw [← compβ a b ha hb, ab, hx]
    apply (CStarRing.mul_star_self_eq_zero_iff (v i)).mp
    apply inj
    rw [← prod, (starβ a ha).mul, Pi.mul_apply, z, zero_mul]
  have off (x : B) : β id (singleAt j x) i = 0 := by
    let v := β id (singleAt j x)
    have ev : β id v = v := congrFun (compβ id id aid aid).symm (singleAt j x)
    have orth (y : B) : v * β id (singleAt i y) = 0 := by
      unfold v
      rw [← (starβ id aid).mul, prod]
      rw [show singleAt j x i = 0 by simp [singleAt, ne], zero_mul,
        show singleAt i (0 : B) = 0 by ext; simp [singleAt], (starβ id aid).zero]
    apply (CStarRing.mul_star_self_eq_zero_iff (v i)).mp
    apply diag
    rw [← prod, (starβ id aid).mul, ev, orth]
    rfl
  exact (detect f af j fi).1 (fun x => vanish g f ag af gf (detect g ag i gi).2 x (off x))
