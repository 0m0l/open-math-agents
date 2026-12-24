import OMAStatements.S_mo_97282

namespace OMA.S_mo_97282

section Alg

variable {V A : Type*} [Fintype A] [DecidableEq V]

def Lap (src : A → V) (rev : A → A) (f : V → ℤ) (v : V) : ℤ :=
  ∑ a : A, if src a = v then f v - f (src (rev a)) else 0

lemma Lap_add (src : A → V) (rev : A → A) (f g : V → ℤ) :
    Lap src rev (f + g) = Lap src rev f + Lap src rev g := by
  funext v
  simp only [Lap, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

lemma Lap_neg (src : A → V) (rev : A → A) (f : V → ℤ) :
    Lap src rev (-f) = -Lap src rev f := by
  funext v
  simp only [Lap, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

lemma Lap_sub (src : A → V) (rev : A → A) (f g : V → ℤ) :
    Lap src rev (f - g) = Lap src rev f - Lap src rev g := by
  rw [sub_eq_add_neg, Lap_add, Lap_neg, ← sub_eq_add_neg]

lemma Lap_smul (src : A → V) (rev : A → A) (c : ℤ) (f : V → ℤ) :
    Lap src rev (c • f) = c • Lap src rev f := by
  funext v
  simp only [Lap, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

lemma Lap_const (src : A → V) (rev : A → A) (c : ℤ) :
    Lap src rev (fun _ => c) = 0 := by
  funext v
  simp [Lap]

lemma sum_Lap [Fintype V] (src : A → V) (rev : Equiv.Perm A) (f : V → ℤ) :
    ∑ v, Lap src rev f v = 0 := by
  simp only [Lap]
  rw [Finset.sum_comm]
  have : ∀ a : A, (∑ v, if src a = v then f v - f (src (rev a)) else 0)
      = f (src a) - f (src (rev a)) := by
    intro a
    rw [Finset.sum_eq_single (src a)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  simp only [this, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp rev (fun a => f (src a))]
  simp

def H (root : V) (src : A → V) (rev : A → A) : AddSubgroup (V → ℤ) where
  carrier := {x | ∃ f : V → ℤ, ∀ w, w ≠ root → x w = Lap src rev f w}
  add_mem' := by
    rintro x y ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨f + g, fun w hw => by rw [Lap_add]; simp [hf w hw, hg w hw]⟩
  zero_mem' := ⟨0, fun w _ => by simp [Lap]⟩
  neg_mem' := by
    rintro x ⟨f, hf⟩
    exact ⟨-f, fun w hw => by rw [Lap_neg]; simp [hf w hw]⟩

lemma mem_H {root : V} {src : A → V} {rev : A → A} {x : V → ℤ} :
    x ∈ H root src rev ↔ ∃ f : V → ℤ, ∀ w, w ≠ root → x w = Lap src rev f w := Iff.rfl

lemma Lap_mem_H (root : V) (src : A → V) (rev : A → A) (f : V → ℤ) :
    Lap src rev f ∈ H root src rev := ⟨f, fun _ _ => rfl⟩

/-- harmonic off the root implies constant -/
lemma harmonic_const [Fintype V] (root : V) (src : A → V) (rev : Equiv.Perm A)
    (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (fun u w => ∃ a, src a = u ∧ src (rev a) = w) root v)
    (f : V → ℤ) (hf : ∀ w, w ≠ root → Lap src rev f w = 0) : ∀ v, f v = f root := by
  have hall : ∀ w, Lap src rev f w = 0 := by
    have hs := sum_Lap src rev f
    rw [Finset.sum_eq_single root (fun b _ hb => hf b hb) (by simp)] at hs
    intro w
    by_cases hw : w = root
    · rw [hw]; exact hs
    · exact hf w hw
  obtain ⟨w0, -, hw0⟩ := Finset.exists_max_image Finset.univ f ⟨root, Finset.mem_univ _⟩
  set M := f w0
  have hstep : ∀ u w, f u = M → (∃ a, src a = u ∧ src (rev a) = w) → f w = M := by
    rintro u w hu ⟨a, ha, hw⟩
    have h0 := hall u
    simp only [Lap] at h0
    have hnn : ∀ b ∈ (Finset.univ : Finset A),
        0 ≤ (if src b = u then f u - f (src (rev b)) else 0) := by
      intro b _
      split_ifs
      · have := hw0 (src (rev b)) (Finset.mem_univ _); omega
      · exact le_refl _
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 a (Finset.mem_univ _)
    simp only [ha, if_true] at this
    have := hw0 w (Finset.mem_univ _)
    rw [← hw]; omega
  have hpath : ∀ u w, Relation.ReflTransGen (fun u w => ∃ a, src a = u ∧ src (rev a) = w) u w →
      f u = M → f w = M := by
    intro u w h hu
    induction h with
    | refl => exact hu
    | tail _ hbc ih => exact hstep _ _ ih hbc
  have hsymm : ∀ u w, Relation.ReflTransGen
      (fun u w => ∃ a, src a = u ∧ src (rev a) = w) u w → Relation.ReflTransGen
      (fun u w => ∃ a, src a = u ∧ src (rev a) = w) w u := by
    intro u w h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      obtain ⟨a, ha, hw⟩ := hbc
      exact Relation.ReflTransGen.head ⟨rev a, hw, by rw [hrev]; exact ha⟩ ih
  have hr : f root = M := hpath w0 root (hsymm _ _ (hconn w0)) rfl
  intro v
  rw [hr]
  exact hpath root v (hconn v) hr

lemma signedCut_eq (src : A → V) (rev : A → A) (s : V → Bool) :
    signedCut src rev s = Lap src rev (fun v => mark (s v)) := rfl

lemma mark_xor (a b : Bool) : mark (xor a b) = mark a + mark b - 2 * (mark a * mark b) := by
  cases a <;> cases b <;> rfl

lemma two_halfCut (src : A → V) (rev : A → A) (s : V → Bool)
    (hs : ∀ v, Even (signedCut src rev s v)) (v : V) :
    halfCut src rev s v + halfCut src rev s v = Lap src rev (fun v => mark (s v)) v := by
  have := hs v
  rw [signedCut_eq] at this
  obtain ⟨k, hk⟩ := this
  simp only [halfCut, signedCut_eq, hk]
  omega

lemma A3a [Fintype V] (root : V) (src : A → V) (rev : Equiv.Perm A) (d : V → ℤ)
    (h : d + d ∈ H root src rev) :
    ∃ s, Bike root src rev s ∧ d - halfCut src rev s ∈ H root src rev := by
  obtain ⟨f, hf⟩ := h
  let s : V → Bool := fun w => decide ((f w - f root) % 2 = 1)
  let g : V → ℤ := fun w => (f w - f root) / 2
  have hms : (fun v => mark (s v)) = f - (fun _ => f root) - (2 : ℤ) • g := by
    funext w
    simp only [s, g, mark, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rcases Int.emod_two_eq_zero_or_one (f w - f root) with h | h <;> simp [h] <;> omega
  have hL : ∀ w, Lap src rev (fun v => mark (s v)) w = Lap src rev f w - 2 * Lap src rev g w := by
    intro w
    rw [hms, Lap_sub, Lap_sub, Lap_smul, Lap_const]
    simp
  have hev : ∀ w, 2 ∣ Lap src rev f w := by
    intro w
    by_cases hw : w = root
    · have hs := sum_Lap src rev f
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ root)] at hs
      have : 2 ∣ ∑ x ∈ Finset.univ.erase root, Lap src rev f x := by
        apply Finset.dvd_sum
        intro x hx
        rw [← hf x (Finset.ne_of_mem_erase hx)]
        simp only [Pi.add_apply]
        exact ⟨d x, by ring⟩
      rw [hw]
      have : Lap src rev f root = -∑ x ∈ Finset.univ.erase root, Lap src rev f x := by
        linarith
      rw [this]
      exact (Int.dvd_neg).2 (by assumption)
    · rw [← hf w hw]
      exact ⟨d w, by simp; ring⟩
  refine ⟨s, ⟨?_, ?_⟩, ⟨g, ?_⟩⟩
  · simp [s]
  · intro w
    rw [signedCut_eq, hL, even_iff_two_dvd]
    exact dvd_sub (hev w) (dvd_mul_right _ _)
  · intro w hw
    have := hf w hw
    simp only [Pi.add_apply] at this
    simp only [Pi.sub_apply, halfCut, signedCut_eq, hL]
    omega

lemma A3b (root : V) (src : A → V) (rev : A → A) (d : V → ℤ) (s : V → Bool)
    (hs : Bike root src rev s) (h : d - halfCut src rev s ∈ H root src rev) :
    d + d ∈ H root src rev := by
  have e : d + d = (d - halfCut src rev s) + (d - halfCut src rev s) +
      Lap src rev (fun v => mark (s v)) := by
    funext v
    have := two_halfCut src rev s hs.2 v
    simp only [Pi.add_apply, Pi.sub_apply]
    linarith
  rw [e]
  exact add_mem (add_mem h h) (Lap_mem_H _ _ _ _)

lemma A4 [Fintype V] (root : V) (src : A → V) (rev : Equiv.Perm A)
    (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (fun u w => ∃ a, src a = u ∧ src (rev a) = w) root v)
    (s : V → Bool) (hs : Bike root src rev s) :
    halfCut src rev s ∈ H root src rev ↔ ∀ v, s v = false := by
  constructor
  · rintro ⟨g, hg⟩
    have hh := harmonic_const root src rev hrev hconn
      ((fun v => mark (s v)) - (2 : ℤ) • g) (by
        intro w hw
        rw [Lap_sub, Lap_smul]
        have := hg w hw
        have h2 := two_halfCut src rev s hs.2 w
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linarith)
    intro v
    have := hh v
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hs.1] at this
    cases hv : s v
    · rfl
    · simp [hv, mark] at this
      omega
  · intro h
    refine ⟨0, fun w _ => ?_⟩
    simp [halfCut, signedCut, h, mark, Lap]

lemma A5 (root : V) (src : A → V) (rev : A → A) (s u : V → Bool)
    (hs : Bike root src rev s) (hu : Bike root src rev u) :
    Bike root src rev (fun v => xor (s v) (u v)) ∧
    halfCut src rev (fun v => xor (s v) (u v)) -
      (halfCut src rev s + halfCut src rev u) ∈ H root src rev := by
  have hm : (fun v => mark (xor (s v) (u v))) = (fun v => mark (s v)) + (fun v => mark (u v))
      - (2 : ℤ) • (fun v => mark (s v) * mark (u v)) := by
    funext v; simp [mark_xor]
  have hL : ∀ w, Lap src rev (fun v => mark (xor (s v) (u v))) w =
      Lap src rev (fun v => mark (s v)) w + Lap src rev (fun v => mark (u v)) w
      - 2 * Lap src rev (fun v => mark (s v) * mark (u v)) w := by
    intro w; rw [hm, Lap_sub, Lap_add, Lap_smul]; simp
  have hb : Bike root src rev (fun v => xor (s v) (u v)) := by
    refine ⟨by simp [hs.1, hu.1], fun w => ?_⟩
    rw [signedCut_eq, hL]
    have h1 := hs.2 w
    have h2 := hu.2 w
    rw [signedCut_eq] at h1 h2
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    exact ⟨a + b - Lap src rev (fun v => mark (s v) * mark (u v)) w, by rw [ha, hb]; ring⟩
  refine ⟨hb, ⟨-(fun v => mark (s v) * mark (u v)), fun w _ => ?_⟩⟩
  have e1 := two_halfCut src rev _ hb.2 w
  have e2 := two_halfCut src rev s hs.2 w
  have e3 := two_halfCut src rev u hu.2 w
  rw [hL] at e1
  rw [Lap_neg]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
  linarith

end Alg

section Act

variable {T K W : Type*} [AddCommGroup K] [AddCommGroup W]

noncomputable def sig (θ : T → K) (hcl : ∀ t k, ∃ t', θ t' = θ t + k) (k : K) (t : T) : T :=
  Classical.choose (hcl t k)

lemma sig_spec (θ : T → K) (hcl : ∀ t k, ∃ t', θ t' = θ t + k) (k : K) (t : T) :
    θ (sig θ hcl k t) = θ t + k := Classical.choose_spec (hcl t k)

noncomputable def actOf (θ : T → K) (hinj : Function.Injective θ)
    (hcl : ∀ t k, ∃ t', θ t' = θ t + k) (π : W →+ K) : Multiplicative W →* Equiv.Perm T where
  toFun d :=
    { toFun := sig θ hcl (π d.toAdd)
      invFun := sig θ hcl (-π d.toAdd)
      left_inv := fun t => hinj (by rw [sig_spec θ hcl, sig_spec θ hcl]; abel)
      right_inv := fun t => hinj (by rw [sig_spec θ hcl, sig_spec θ hcl]; abel) }
  map_one' := by
    ext t
    show sig θ hcl (π (Multiplicative.toAdd 1)) t = t
    exact hinj (by rw [sig_spec θ hcl]; simp)
  map_mul' := by
    intro a b
    ext t
    show sig θ hcl (π (Multiplicative.toAdd (a * b))) t =
      sig θ hcl (π (Multiplicative.toAdd a)) (sig θ hcl (π (Multiplicative.toAdd b)) t)
    exact hinj (by rw [sig_spec θ hcl, sig_spec θ hcl, sig_spec θ hcl, toAdd_mul, map_add]; abel)

lemma actOf_apply (θ : T → K) (hinj : Function.Injective θ)
    (hcl : ∀ t k, ∃ t', θ t' = θ t + k) (π : W →+ K) (d : W) (t : T) :
    actOf θ hinj hcl π (Multiplicative.ofAdd d) t = sig θ hcl (π d) t := rfl

lemma actOf_spec (θ : T → K) (hinj : Function.Injective θ)
    (hcl : ∀ t k, ∃ t', θ t' = θ t + k) (π : W →+ K) (d : W) (t : T) :
    θ (actOf θ hinj hcl π (Multiplicative.ofAdd d) t) = θ t + π d := sig_spec _ _ _ _

lemma actOf_eq_iff (θ : T → K) (hinj : Function.Injective θ)
    (hcl : ∀ t k, ∃ t', θ t' = θ t + k) (π : W →+ K) (d d' : W) :
    actOf θ hinj hcl π (Multiplicative.ofAdd d) = actOf θ hinj hcl π (Multiplicative.ofAdd d') ↔
      (Nonempty T → π d = π d') := by
  constructor
  · rintro h ⟨t⟩
    have := congrArg θ (congrFun (congrArg DFunLike.coe h) t)
    rw [actOf_spec θ hinj hcl, actOf_spec θ hinj hcl] at this
    exact add_left_cancel this
  · intro h
    ext t
    rw [actOf_apply, actOf_apply, h ⟨t⟩]

end Act

section Idx

variable {V A : Type*}

noncomputable def bse (src : A → V) (x : V) (h : ∃ a, src a = x) : A := Classical.choose h

lemma bse_congr (src : A → V) (x y : V) (hx : ∃ a, src a = x) (hy : ∃ a, src a = y)
    (h : x = y) : bse src x hx = bse src y hy := by subst h; rfl

noncomputable def baseOf (src : A → V) (b : A) : A := bse src (src b) ⟨b, rfl⟩

lemma src_baseOf (src : A → V) (b : A) : src (baseOf src b) = src b :=
  Classical.choose_spec (⟨b, rfl⟩ : ∃ a, src a = src b)

lemma baseOf_congr (src : A → V) {b c : A} (h : src b = src c) :
    baseOf src b = baseOf src c := bse_congr src _ _ _ _ h

variable (src : A → V) (next : Equiv.Perm A)
  (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b)

open Classical in
noncomputable def idx (b : A) : ℕ :=
  Nat.find (hcyc (baseOf src b) b (src_baseOf src b))

lemma idx_spec (b : A) : next^[idx src next hcyc b] (baseOf src b) = b := by
  classical
  unfold idx
  convert Nat.find_spec (hcyc (baseOf src b) b (src_baseOf src b))

lemma idx_le (b : A) (k : ℕ) (hk : next^[k] (baseOf src b) = b) : idx src next hcyc b ≤ k := by
  classical
  unfold idx
  convert Nat.find_min' (hcyc (baseOf src b) b (src_baseOf src b)) hk

lemma idx_inj {b c : A} (h : src b = src c) (hi : idx src next hcyc b = idx src next hcyc c) :
    b = c := by
  have hb := idx_spec src next hcyc b
  have hc := idx_spec src next hcyc c
  rw [hi, baseOf_congr src h] at hb
  rw [← hb, hc]


lemma idx_next_of_ne (hsrc : ∀ a, src (next a) = src a) (b : A) (hb : next b ≠ baseOf src b) :
    idx src next hcyc (next b) = idx src next hcyc b + 1 := by
  have hbase : baseOf src (next b) = baseOf src b := baseOf_congr src (hsrc b)
  have h1 : next^[idx src next hcyc b + 1] (baseOf src (next b)) = next b := by
    rw [hbase, Function.iterate_succ_apply', idx_spec]
  have hle := idx_le src next hcyc (next b) _ h1
  have hge : idx src next hcyc b + 1 ≤ idx src next hcyc (next b) := by
    have hs := idx_spec src next hcyc (next b)
    rw [hbase] at hs
    rcases hj : idx src next hcyc (next b) with _ | j
    · rw [hj] at hs; exact absurd hs.symm hb
    · rw [hj, Function.iterate_succ_apply'] at hs
      have := next.injective hs
      have := idx_le src next hcyc b j this
      omega
  omega

lemma idx_next_of_eq (hsrc : ∀ a, src (next a) = src a) (b : A) (hb : next b = baseOf src b) :
    idx src next hcyc (next b) = 0 ∧
      ∀ c, src c = src b → idx src next hcyc c ≤ idx src next hcyc b := by
  have hbase : baseOf src (next b) = baseOf src b := baseOf_congr src (hsrc b)
  refine ⟨?_, ?_⟩
  · have := idx_le src next hcyc (next b) 0 (by rw [hbase, hb]; rfl)
    omega
  · intro c hc
    by_contra hlt
    push Not at hlt
    have hcb : baseOf src c = baseOf src b := baseOf_congr src hc
    have hper : next^[idx src next hcyc b + 1] (baseOf src b) = baseOf src b := by
      rw [Function.iterate_succ_apply', idx_spec, hb]
    have hcs := idx_spec src next hcyc c
    have key : next^[idx src next hcyc c - (idx src next hcyc b + 1)] (baseOf src c) = c := by
      rw [hcb]
      conv_lhs => rw [← hper]
      rw [← Function.iterate_add_apply]
      rw [← hcb, Nat.sub_add_cancel (by omega), hcs]
    have := idx_le src next hcyc c _ key
    omega

end Idx

section Rotor

variable {V A : Type*} [Fintype A] [DecidableEq V]

def dv (src : A → V) (rev : A → A) (N : A → ℤ) (w : V) : ℤ :=
  (∑ a, if src a = w then N a else 0) - ∑ a, if src (rev a) = w then N a else 0

lemma dv_add (src : A → V) (rev : A → A) (N N' : A → ℤ) :
    dv src rev (N + N') = dv src rev N + dv src rev N' := by
  funext w
  simp only [dv, Pi.add_apply]
  have h1 : (∑ a, if src a = w then N a + N' a else 0) =
      (∑ a, if src a = w then N a else 0) + ∑ a, if src a = w then N' a else 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  have h2 : (∑ a, if src (rev a) = w then N a + N' a else 0) =
      (∑ a, if src (rev a) = w then N a else 0) + ∑ a, if src (rev a) = w then N' a else 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  rw [h1, h2]; ring

lemma dv_neg (src : A → V) (rev : A → A) (N : A → ℤ) :
    dv src rev (-N) = -dv src rev N := by
  funext w
  simp only [dv, Pi.neg_apply]
  have h1 : (∑ a, if src a = w then -N a else 0) = -∑ a, if src a = w then N a else 0 := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  have h2 : (∑ a, if src (rev a) = w then -N a else 0) =
      -∑ a, if src (rev a) = w then N a else 0 := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  rw [h1, h2]; ring

lemma dv_sub (src : A → V) (rev : A → A) (N N' : A → ℤ) :
    dv src rev (N - N') = dv src rev N - dv src rev N' := by
  rw [sub_eq_add_neg, dv_add, dv_neg, ← sub_eq_add_neg]

lemma dv_comp_src (src : A → V) (rev : Equiv.Perm A) (hrev : ∀ a, rev (rev a) = a)
    (f : V → ℤ) : dv src rev (fun a => f (src a)) = Lap src rev f := by
  funext w
  simp only [dv, Lap]
  have : (∑ a, if src (rev a) = w then f (src a) else 0) =
      ∑ a, if src a = w then f (src (rev a)) else 0 := by
    rw [← Equiv.sum_comp rev]
    simp only [hrev]
  rw [this, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by split_ifs with h <;> simp [h]

lemma dv_single [DecidableEq A] (src : A → V) (rev : A → A) (b : A) (w : V) :
    dv src rev (fun a => if a = b then 1 else 0) w =
      (if src b = w then 1 else 0) - (if src (rev b) = w then 1 else 0) := by
  simp only [dv]
  congr 1
  · rw [Finset.sum_eq_single b] <;> intros <;> simp_all
  · rw [Finset.sum_eq_single b] <;> intros <;> simp_all

variable (root : V) (src : A → V) (rev next : Equiv.Perm A)
  (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b)

noncomputable def nvec (ρ : V → Option A) (b : A) : ℤ :=
  if src b = root then 0 else
    (ρ (src b)).elim 0 (fun a => if idx src next hcyc b ≤ idx src next hcyc a then 1 else 0)

noncomputable def Phi (s : V × (V → Option A)) : V → ℤ :=
  (fun w => if w = s.1 then 1 else 0) + dv src rev (nvec root src next hcyc s.2)

def Good (ρ : V → Option A) : Prop :=
  ρ root = none ∧ ∀ u, u ≠ root → ∃ a, ρ u = some a ∧ src a = u

lemma step_of_ne {p : V} {ρ : V → Option A} {a : A} (hp : p ≠ root) (ha : ρ p = some a) :
    step root src rev next (p, ρ) = (src (rev (next a)), Function.update ρ p (some (next a))) := by
  simp [step, hp, ha]

lemma step_of_eq (ρ : V → Option A) :
    step root src rev next (root, ρ) = (root, ρ) := by
  simp [step]

lemma step_good (hsrc : ∀ a, src (next a) = src a) (s : V × (V → Option A))
    (hs : Good root src s.2) : Good root src (step root src rev next s).2 := by
  obtain ⟨p, ρ⟩ := s
  change Good root src ρ at hs
  by_cases hp : p = root
  · subst hp; rw [step_of_eq]; exact hs
  obtain ⟨a, ha, hsa⟩ := hs.2 p hp
  rw [step_of_ne root src rev next hp ha]
  refine ⟨(Function.update_of_ne (Ne.symm hp) _ _).trans hs.1, fun u hu => ?_⟩
  by_cases hup : u = p
  · subst hup; exact ⟨next a, by simp, by rw [hsrc, hsa]⟩
  · show ∃ b, Function.update ρ p (some (next a)) u = some b ∧ src b = u
    rw [Function.update_of_ne hup]; exact hs.2 u hu

lemma step_phi [DecidableEq A] (hrev : ∀ a, rev (rev a) = a)
    (hsrc : ∀ a, src (next a) = src a) (s : V × (V → Option A))
    (hs : Good root src s.2) : ∃ g : V → ℤ,
      Phi root src rev next hcyc (step root src rev next s) =
        Phi root src rev next hcyc s + Lap src rev g := by
  obtain ⟨p, ρ⟩ := s
  change Good root src ρ at hs
  by_cases hp : p = root
  · refine ⟨0, ?_⟩
    subst hp
    rw [step_of_eq, show Lap src rev (0 : V → ℤ) = 0 from by funext; simp [Lap]]; simp
  obtain ⟨a, ha, hsa⟩ := hs.2 p hp
  rw [step_of_ne root src rev next hp ha]
  have hsb : src (next a) = p := by rw [hsrc, hsa]
  obtain ⟨g, hg⟩ : ∃ g : V → ℤ,
    g = fun w => if w = p then (if next a = baseOf src a then -1 else 0) else 0 := ⟨_, rfl⟩
  refine ⟨g, ?_⟩
  have hn : nvec root src next hcyc (Function.update ρ p (some (next a))) =
      nvec root src next hcyc ρ + (fun c => if c = next a then 1 else 0) +
        (fun c => g (src c)) := by
    funext c
    simp only [Pi.add_apply, nvec, hg]
    by_cases hc : src c = root
    · have : c ≠ next a := fun h => hp (by rw [← hsb, ← h, hc])
      simp [hc, this, Ne.symm hp]
    by_cases hcp : src c = p
    · simp only [hcp, Function.update_self, Option.elim, ha, if_true]
      have hcb : src c = src (next a) := by rw [hcp, hsb]
      have hca : src c = src a := by rw [hcp, hsa]
      by_cases hw : next a = baseOf src a
      · obtain ⟨h0, hle⟩ := idx_next_of_eq src next hcyc hsrc a hw
        have := hle c hca
        simp only [hw, if_true]
        by_cases hcb' : c = next a
        · subst hcb'; rw [← hw]; simp [h0]
        · have : idx src next hcyc c ≠ 0 := fun h =>
            hcb' (idx_inj src next hcyc hcb (by rw [h, h0]))
          rw [← hw]
          simp only [hcb', if_false]
          split_ifs <;> omega
      · have h1 := idx_next_of_ne src next hcyc hsrc a hw
        simp only [hw, if_false]
        by_cases hcb' : c = next a
        · subst hcb'; simp only [h1, if_true]; split_ifs <;> omega
        · have : idx src next hcyc c ≠ idx src next hcyc (next a) := fun h =>
            hcb' (idx_inj src next hcyc hcb h)
          simp only [hcb', if_false]
          rw [h1] at this
          split_ifs <;> omega
    · have : c ≠ next a := fun h => hcp (by rw [h, hsb])
      simp [hc, hcp, this]
  simp only [Phi]
  rw [hn, dv_add, dv_add, dv_comp_src src rev hrev g]
  funext w
  simp only [Pi.add_apply]
  rw [dv_single, hsb]
  simp only [eq_comm (a := p), eq_comm (a := src (rev (next a)))]
  split_ifs <;> omega

end Rotor

section Inj

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]

lemma exists_boundary (f : V → V) (P : V → Prop) (n : ℕ) :
    ∀ x, P x → ¬ P (f^[n] x) → ∃ y, P y ∧ ¬ P (f y) := by
  induction n with
  | zero => intro x hx hn; exact absurd hx hn
  | succ n ih =>
    intro x hx hn
    rw [Function.iterate_succ_apply] at hn
    by_cases hfx : P (f x)
    · exact ih _ hfx hn
    · exact ⟨x, hx, hfx⟩

lemma max_lemma (root : V) (src : A → V) (rev : Equiv.Perm A) (hrev : ∀ a, rev (rev a) = a)
    (t' : V → Option A) (htree : ∀ v, ∃ n : ℕ, (parent root src rev t')^[n] v = root)
    (N : A → ℤ) (hroot : ∀ a, src a = root → N a = 0)
    (hloc : ∀ u, u ≠ root → ∃ a1, t' u = some a1 ∧ src a1 = u ∧
      ∀ b, src b = u → N b ≤ N a1 ∧ N a1 ≤ N b + 1)
    (hdiv : ∀ w, w ≠ root → dv src rev N w = 0) : ∀ a, N a ≤ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨a, ha⟩ := hcon
  obtain ⟨am, -, hmax⟩ := Finset.exists_max_image Finset.univ N ⟨a, Finset.mem_univ _⟩
  have hM : 0 < N am := lt_of_lt_of_le ha (hmax a (Finset.mem_univ _))
  set M := N am with hMdef
  let S : V → Prop := fun u => u ≠ root ∧ ∃ b, src b = u ∧ N b = M
  let Sf := Finset.univ.filter S
  have hmemS : ∀ u, u ∈ Sf ↔ S u := fun u => by simp [Sf]
  have h1 : ∑ w ∈ Sf, dv src rev N w = 0 :=
    Finset.sum_eq_zero fun w hw => hdiv w ((hmemS w).1 hw).1
  have h2 : ∑ w ∈ Sf, dv src rev N w =
      (∑ a, if src a ∈ Sf then N a else 0) - ∑ a, if src (rev a) ∈ Sf then N a else 0 := by
    simp only [dv, Finset.sum_sub_distrib]
    rw [Finset.sum_comm, Finset.sum_comm (s := Sf)]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_ite_eq]
    · exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_ite_eq]
  have h3 : (∑ a, if src a ∈ Sf then (M - 1) else 0) =
      ∑ a, if src (rev a) ∈ Sf then (M - 1) else 0 := by
    rw [← Equiv.sum_comp rev (fun a => if src (rev a) ∈ Sf then (M - 1) else 0)]
    simp only [hrev]
  let T : A → ℤ := fun a => ((if src a ∈ Sf then 1 else 0) - (if src (rev a) ∈ Sf then 1 else 0))
    * (N a - (M - 1))
  have hT : ∑ a, T a = 0 := by
    have : ∀ a, T a = ((if src a ∈ Sf then N a else 0) - (if src (rev a) ∈ Sf then N a else 0))
        - ((if src a ∈ Sf then (M - 1) else 0) - (if src (rev a) ∈ Sf then (M - 1) else 0)) := by
      intro a; simp only [T]; split_ifs <;> ring
    simp only [this, Finset.sum_sub_distrib]
    rw [← h2, h1, h3]; ring
  have hinS : ∀ u, S u → ∃ a1, t' u = some a1 ∧ src a1 = u ∧ N a1 = M ∧
      ∀ b, src b = u → M - 1 ≤ N b := by
    rintro u ⟨hu, b, hb, hbM⟩
    obtain ⟨a1, h1, h2, h3⟩ := hloc u hu
    have e := h3 b hb
    have := hmax a1 (Finset.mem_univ _)
    refine ⟨a1, h1, h2, by omega, fun c hc => ?_⟩
    have := h3 c hc
    omega
  have hnotS : ∀ a, ¬ S (src a) → N a ≤ M - 1 := by
    intro a hna
    have := hmax a (Finset.mem_univ _)
    by_cases hr : src a = root
    · rw [hroot a hr]; omega
    · by_contra hc
      exact hna ⟨hr, a, rfl, by omega⟩
  have hTnn : ∀ a ∈ (Finset.univ : Finset A), 0 ≤ T a := by
    intro a _
    simp only [T, hmemS]
    by_cases hs : S (src a) <;> by_cases ht : S (src (rev a)) <;> simp only [hs, ht, if_true, if_false]
    · simp
    · obtain ⟨a1, -, -, -, hb⟩ := hinS _ hs
      have := hb a rfl
      nlinarith
    · have := hnotS a hs
      nlinarith
    · simp
  have hS0 : S (src am) := by
    refine ⟨fun h => ?_, am, rfl, rfl⟩
    have := hroot am h
    omega
  obtain ⟨n, hn⟩ := htree (src am)
  obtain ⟨y, hy, hpy⟩ := exists_boundary (parent root src rev t') S n (src am) hS0
    (by rw [hn]; exact fun h => h.1 rfl)
  obtain ⟨a1, ha1, hsa1, hNa1, -⟩ := hinS y hy
  have hpar : parent root src rev t' y = src (rev a1) := by simp [parent, ha1]
  rw [hpar] at hpy
  have hpos : 0 < T a1 := by
    simp only [T, hmemS, hsa1, hy, hpy, if_true, if_false, hNa1]
    omega
  have := Finset.sum_pos' hTnn ⟨a1, Finset.mem_univ _, hpos⟩
  omega

end Inj

section Inj2

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]
  (root : V) (src : A → V) (rev next : Equiv.Perm A)
  (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b)

lemma nvec_at (ρ : V → Option A) {u : V} (hu : u ≠ root) {a : A} (hρ : ρ u = some a)
    {b : A} (hb : src b = u) :
    nvec root src next hcyc ρ b = if idx src next hcyc b ≤ idx src next hcyc a then 1 else 0 := by
  simp [nvec, hb, hu, hρ]

lemma nvec_root (ρ : V → Option A) {b : A} (hb : src b = root) :
    nvec root src next hcyc ρ b = 0 := by
  simp [nvec, hb]

lemma inj_core (hrev : ∀ a, rev (rev a) = a) (t t' : Trees root src rev)
    (h : dv src rev (nvec root src next hcyc t'.val) - dv src rev (nvec root src next hcyc t.val)
      ∈ H root src rev) : t = t' := by
  obtain ⟨f, hf⟩ := h
  let N : A → ℤ := nvec root src next hcyc t'.val - nvec root src next hcyc t.val
    - (fun a => (fun v => f v - f root) (src a))
  have hdvN : ∀ w, w ≠ root → dv src rev N w = 0 := by
    intro w hw
    have hc := dv_comp_src src rev hrev (fun v => f v - f root)
    have : Lap src rev (fun v => f v - f root) = Lap src rev f := by
      rw [show (fun v => f v - f root) = f - (fun _ => f root) from rfl, Lap_sub, Lap_const,
        sub_zero]
    rw [this] at hc
    simp only [N, dv_sub, hc]
    have := hf w hw
    simp only [Pi.sub_apply] at this ⊢
    omega
  have hroot : ∀ a, src a = root → N a = 0 := by
    intro a ha
    simp [N, nvec_root root src next hcyc _ ha, ha]
  have hloc : ∀ u, u ≠ root → ∃ a0 a1, t.val u = some a0 ∧ t'.val u = some a1 ∧
      src a0 = u ∧ src a1 = u ∧ (∀ b, src b = u → N a0 ≤ N b ∧ N b ≤ N a1 ∧ N a1 ≤ N a0 + 1) ∧
      (N a0 = N a1 → a0 = a1) := by
    intro u hu
    obtain ⟨a0, h0, hs0⟩ := t.2.2.1 u hu
    obtain ⟨a1, h1, hs1⟩ := t'.2.2.1 u hu
    have hN : ∀ b, src b = u → N b = (if idx src next hcyc b ≤ idx src next hcyc a1 then 1 else 0)
        - (if idx src next hcyc b ≤ idx src next hcyc a0 then 1 else 0) - (f u - f root) := by
      intro b hb
      simp only [N, Pi.sub_apply, nvec_at root src next hcyc _ hu h0 hb,
        nvec_at root src next hcyc _ hu h1 hb, hb]
    refine ⟨a0, a1, h0, h1, hs0, hs1, fun b hb => ?_, fun he => ?_⟩
    · rw [hN b hb, hN a0 hs0, hN a1 hs1]
      split_ifs <;> omega
    · rw [hN a0 hs0, hN a1 hs1] at he
      apply idx_inj src next hcyc (hs0.trans hs1.symm)
      split_ifs at he <;> omega
  have hle : ∀ a, N a ≤ 0 := by
    refine max_lemma root src rev hrev t'.val t'.2.2.2 N hroot (fun u hu => ?_) hdvN
    obtain ⟨a0, a1, -, h1, hs0, hs1, hb, -⟩ := hloc u hu
    refine ⟨a1, h1, hs1, fun b hbu => ?_⟩
    have := hb b hbu
    have := hb a0 hs0
    omega
  have hge : ∀ a, (-N) a ≤ 0 := by
    refine max_lemma root src rev hrev t.val t.2.2.2 (-N) (fun a ha => by simp [hroot a ha])
      (fun u hu => ?_) (fun w hw => by rw [dv_neg]; simp [hdvN w hw])
    obtain ⟨a0, a1, h0, -, hs0, hs1, hb, -⟩ := hloc u hu
    refine ⟨a0, h0, hs0, fun b hbu => ?_⟩
    have := hb b hbu
    simp only [Pi.neg_apply]
    omega
  apply Subtype.ext
  funext u
  by_cases hu : u = root
  · rw [hu, t.2.1, t'.2.1]
  · obtain ⟨a0, a1, h0, h1, -, -, -, he⟩ := hloc u hu
    have e0 := hle a0
    have e1 := hge a0
    have e2 := hle a1
    have e3 := hge a1
    simp only [Pi.neg_apply] at e1 e3
    rw [h0, h1, he (by omega)]

end Inj2

section Term

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]
  (root : V) (src : A → V) (rev next : Equiv.Perm A)

lemma conn_symm (hrev : ∀ a, rev (rev a) = a) (u w : V)
    (h : Relation.ReflTransGen (fun u w => ∃ a, src a = u ∧ src (rev a) = w) u w) :
    Relation.ReflTransGen (fun u w => ∃ a, src a = u ∧ src (rev a) = w) w u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    obtain ⟨a, ha, hw⟩ := hbc
    exact Relation.ReflTransGen.head ⟨rev a, hw, by rw [hrev]; exact ha⟩ ih

def cnt (f : ℕ → V) (n : ℕ) (u : V) : ℕ := ((Finset.range n).filter (fun k => f k = u)).card

lemma cnt_succ (f : ℕ → V) (n : ℕ) (u : V) :
    cnt f (n + 1) u = cnt f n u + if f n = u then 1 else 0 := by
  simp only [cnt, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

lemma cnt_mono (f : ℕ → V) (u : V) {m n : ℕ} (h : m ≤ n) : cnt f m u ≤ cnt f n u := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => rw [cnt_succ]; omega

lemma good_iter (hsrc : ∀ a, src (next a) = src a) (s0 : V × (V → Option A))
    (hs0 : Good root src s0.2) (n : ℕ) : Good root src ((step root src rev next)^[n] s0).2 := by
  induction n with
  | zero => exact hs0
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step_good root src rev next hsrc _ ih

lemma rot_iter (hsrc : ∀ a, src (next a) = src a) (s0 : V × (V → Option A))
    (hs0 : Good root src s0.2) (u : V) (hu : u ≠ root) (n : ℕ) :
    ((step root src rev next)^[n] s0).2 u =
      Option.map (next^[cnt (fun k => ((step root src rev next)^[k] s0).1) n u]) (s0.2 u) := by
  induction n with
  | zero =>
    simp only [cnt, Finset.range_zero, Finset.filter_empty, Finset.card_empty,
      Function.iterate_zero, id]
    cases s0.2 u <;> rfl
  | succ n ih =>
    rw [cnt_succ]
    have hg := good_iter root src rev next hsrc s0 hs0 n
    rw [Function.iterate_succ_apply']
    generalize hsn : (step root src rev next)^[n] s0 = sn at ih hg ⊢
    obtain ⟨p, ρ⟩ := sn
    change Good root src ρ at hg
    simp only at ih ⊢
    by_cases hp : p = root
    · subst hp
      rw [step_of_eq, if_neg (Ne.symm hu), add_zero]
      exact ih
    obtain ⟨a, ha, -⟩ := hg.2 p hp
    rw [step_of_ne root src rev next hp ha]
    by_cases hup : p = u
    · subst hup
      rw [if_pos rfl]
      simp only [Function.update_self]
      rw [ha] at ih
      cases h0 : s0.2 p with
      | none => rw [h0] at ih; simp at ih
      | some a0 =>
        rw [h0] at ih
        simp only [Option.map_some, Option.some.injEq] at ih ⊢
        rw [Function.iterate_succ_apply', ih]
    · rw [if_neg hup, add_zero]
      simp only [Function.update_of_ne (Ne.symm hup)]
      exact ih

lemma terminates (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (fun u w => ∃ a, src a = u ∧ src (rev a) = w) root v)
    (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b)
    (s0 : V × (V → Option A)) (hs0 : Good root src s0.2) :
    ∃ n, ((step root src rev next)^[n] s0).1 = root := by
  classical
  by_contra hne
  push Not at hne
  set f : ℕ → V := fun k => ((step root src rev next)^[k] s0).1 with hf
  have hInf0 : ∃ u, ∀ N, ∃ n, N ≤ n ∧ f n = u := by
    by_contra h
    push Not at h
    choose Nf hNf using h
    have := hNf (f (∑ u, Nf u)) (∑ u, Nf u)
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
    exact this rfl
  have hprop : ∀ u, (∀ N, ∃ n, N ≤ n ∧ f n = u) → ∀ b, src b = u →
      ∀ N, ∃ n, N ≤ n ∧ f n = src (rev b) := by
    intro u hInf b hb N
    have hu : u ≠ root := by
      obtain ⟨n, -, hn⟩ := hInf 0
      rw [← hn]; exact hne n
    obtain ⟨a0, ha0, hsa0⟩ := hs0.2 u hu
    obtain ⟨j, hj⟩ := hcyc a0 b (hsa0.trans hb.symm)
    have hP := orderOf_pos next
    set P := orderOf next
    set cs := j + P * (cnt f N u + 1) with hcs
    have hcs1 : cnt f N u + 1 ≤ cs := by
      have : cnt f N u + 1 ≤ P * (cnt f N u + 1) := Nat.le_mul_of_pos_left _ hP
      omega
    have hunb : ∀ c, ∃ n, c ≤ cnt f n u := by
      intro c
      induction c with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ c ih =>
        obtain ⟨n, hn⟩ := ih
        obtain ⟨m, hm, hfm⟩ := hInf n
        refine ⟨m + 1, ?_⟩
        rw [cnt_succ, if_pos hfm]
        have := cnt_mono f u hm
        omega
    have hex : ∃ n, cs ≤ cnt f n u := hunb cs
    have hk := Nat.find_spec hex
    have hk0 : Nat.find hex ≠ 0 := by
      intro h0
      rw [h0] at hk
      simp [cnt] at hk
      omega
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hmin : ¬ cs ≤ cnt f n u := Nat.find_min hex (by omega)
    rw [hn, cnt_succ] at hk
    have hfn : f n = u := by
      by_contra h; rw [if_neg h] at hk; omega
    rw [if_pos hfn] at hk
    have hceq : cnt f (n + 1) u = cs := by rw [cnt_succ, if_pos hfn]; omega
    have hNn : N ≤ n := by
      by_contra h
      have := cnt_mono f u (show n + 1 ≤ N by omega)
      omega
    refine ⟨n + 1, by omega, ?_⟩
    have hrot := rot_iter root src rev next hsrc s0 hs0 u hu (n + 1)
    rw [ha0] at hrot
    simp only [Option.map_some] at hrot
    have hper : next^[cs] a0 = b := by
      rw [hcs, Equiv.Perm.iterate_eq_pow, pow_add, pow_mul, pow_orderOf_eq_one, one_pow,
        mul_one, ← Equiv.Perm.iterate_eq_pow, hj]
    change cnt f (n + 1) u = cs at hceq
    rw [show cnt (fun k => ((step root src rev next)^[k] s0).1) (n + 1) u = cs from hceq,
      hper] at hrot
    have hg := good_iter root src rev next hsrc s0 hs0 n
    simp only [hf]
    rw [Function.iterate_succ_apply'] at hrot ⊢
    have hfn' : ((step root src rev next)^[n] s0).1 = u := hfn
    generalize (step root src rev next)^[n] s0 = sn at hrot hg hfn'
    obtain ⟨p, ρ⟩ := sn
    change Good root src ρ at hg
    simp only at hfn'
    subst hfn'
    obtain ⟨a, ha, -⟩ := hg.2 p hu
    rw [step_of_ne root src rev next hu ha] at hrot ⊢
    simp only [Function.update_self, Option.some.injEq] at hrot
    rw [hrot]
  obtain ⟨u0, hu0⟩ := hInf0
  have hpath := conn_symm src rev hrev _ _ (hconn u0)
  have : ∀ w, Relation.ReflTransGen (fun u w => ∃ a, src a = u ∧ src (rev a) = w) u0 w →
      ∀ N, ∃ n, N ≤ n ∧ f n = w := by
    intro w h
    induction h with
    | refl => exact hu0
    | tail _ hbc ih =>
      obtain ⟨a, ha, hw⟩ := hbc
      rw [← hw]
      exact hprop _ ih a ha
  obtain ⟨n, -, hn⟩ := this root hpath 0
  exact hne n hn

def Inv (p : V) (ρ : V → Option A) : Prop :=
  ∀ w, ∃ n : ℕ, (parent root src rev ρ)^[n] w = root ∨ (parent root src rev ρ)^[n] w = p

lemma step_Inv (s : V × (V → Option A)) (hg : Good root src s.2) (hi : Inv root src rev s.1 s.2) :
    Inv root src rev (step root src rev next s).1 (step root src rev next s).2 := by
  obtain ⟨p, ρ⟩ := s
  change Good root src ρ at hg
  change Inv root src rev p ρ at hi
  by_cases hp : p = root
  · subst hp; rw [step_of_eq]; exact hi
  obtain ⟨a, ha, -⟩ := hg.2 p hp
  rw [step_of_ne root src rev next hp ha]
  simp only
  have hpar_ne : ∀ x, x ≠ p → parent root src rev (Function.update ρ p (some (next a))) x =
      parent root src rev ρ x := by
    intro x hx; simp [parent, Function.update_of_ne hx]
  have hpar_p : parent root src rev (Function.update ρ p (some (next a))) p =
      src (rev (next a)) := by simp [parent]
  have key : ∀ n w, ((parent root src rev ρ)^[n] w = root ∨ (parent root src rev ρ)^[n] w = p) →
      ∃ m : ℕ, (parent root src rev (Function.update ρ p (some (next a))))^[m] w = root ∨
        (parent root src rev (Function.update ρ p (some (next a))))^[m] w = src (rev (next a)) := by
    intro n
    induction n with
    | zero =>
      intro w hw
      simp only [Function.iterate_zero, id] at hw
      rcases hw with hw | hw
      · exact ⟨0, Or.inl hw⟩
      · exact ⟨1, Or.inr (by rw [hw]; simpa using hpar_p)⟩
    | succ n ih =>
      intro w hw
      by_cases hwp : w = p
      · exact ⟨1, Or.inr (by rw [hwp]; simpa using hpar_p)⟩
      rw [Function.iterate_succ_apply] at hw
      obtain ⟨m, hm⟩ := ih _ hw
      refine ⟨m + 1, ?_⟩
      rw [Function.iterate_succ_apply, hpar_ne w hwp]
      exact hm
  intro w
  obtain ⟨n, hn⟩ := hi w
  exact key n w hn

lemma route_tree (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (fun u w => ∃ a, src a = u ∧ src (rev a) = w) root v)
    (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b)
    (v : V) (t : Trees root src rev) :
    ∃ n, ((step root src rev next)^[n] (v, t.val)).1 = root ∧
      Good root src ((step root src rev next)^[n] (v, t.val)).2 ∧
      ∀ w, ∃ m : ℕ, (parent root src rev ((step root src rev next)^[n] (v, t.val)).2)^[m] w
        = root := by
  have hs0 : Good root src (v, t.val).2 := ⟨t.2.1, t.2.2.1⟩
  obtain ⟨n, hn⟩ := terminates root src rev next hrev hconn hsrc hcyc _ hs0
  refine ⟨n, hn, good_iter root src rev next hsrc _ hs0 n, ?_⟩
  have hinv : ∀ k, Inv root src rev ((step root src rev next)^[k] (v, t.val)).1
      ((step root src rev next)^[k] (v, t.val)).2 := by
    intro k
    induction k with
    | zero =>
      intro w
      obtain ⟨m, hm⟩ := t.2.2.2 w
      exact ⟨m, Or.inl hm⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact step_Inv root src rev next _ (good_iter root src rev next hsrc _ hs0 k) ih
  intro w
  obtain ⟨m, hm⟩ := hinv n w
  rw [hn] at hm
  exact ⟨m, hm.elim id id⟩

end Term

section Final

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]
  (root : V) (src : A → V) (rev next : Equiv.Perm A)
  (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b)

noncomputable def theta (t : Trees root src rev) : (V → ℤ) ⧸ H root src rev :=
  QuotientAddGroup.mk' (H root src rev) (dv src rev (nvec root src next hcyc t.val))

lemma theta_inj (hrev : ∀ a, rev (rev a) = a) :
    Function.Injective (theta root src rev next hcyc) := by
  intro t t' h
  simp only [theta, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_iff_sub_mem] at h
  exact (inj_core root src rev next hcyc hrev t' t h).symm

lemma route_theta (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (fun u w => ∃ a, src a = u ∧ src (rev a) = w) root v)
    (hsrc : ∀ a, src (next a) = src a) (v : V) (t : Trees root src rev) :
    ∃ n, ∃ t' : Trees root src rev, (step root src rev next)^[n] (v, t.val) = (root, t'.val) ∧
      theta root src rev next hcyc t' = theta root src rev next hcyc t +
        QuotientAddGroup.mk' (H root src rev) (fun w => if w = v then 1 else 0) := by
  classical
  obtain ⟨n, hn, hg, htr⟩ := route_tree root src rev next hrev hconn hsrc hcyc v t
  let t' : Trees root src rev := ⟨((step root src rev next)^[n] (v, t.val)).2, hg.1, hg.2, htr⟩
  refine ⟨n, t', Prod.ext hn rfl, ?_⟩
  have hs0 : Good root src (v, t.val).2 := ⟨t.2.1, t.2.2.1⟩
  have hphi : ∀ k, ∃ g : V → ℤ, Phi root src rev next hcyc ((step root src rev next)^[k] (v, t.val))
      = Phi root src rev next hcyc (v, t.val) + Lap src rev g := by
    intro k
    induction k with
    | zero => exact ⟨0, by funext w; simp [Lap]⟩
    | succ k ih =>
      obtain ⟨g, hg⟩ := ih
      obtain ⟨g', hg'⟩ := step_phi root src rev next hcyc hrev hsrc _
        (good_iter root src rev next hsrc _ hs0 k)
      refine ⟨g + g', ?_⟩
      rw [Function.iterate_succ_apply', hg', hg, Lap_add, add_assoc]
  obtain ⟨g, hg⟩ := hphi n
  simp only [Phi, hn] at hg
  simp only [theta, QuotientAddGroup.mk'_apply]
  rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq_iff_sub_mem]
  have e : dv src rev (nvec root src next hcyc t'.val) -
      (dv src rev (nvec root src next hcyc t.val) + fun w => if w = v then 1 else 0) =
      Lap src rev g - (fun w => if w = root then 1 else 0) := by
    funext w
    have := congrFun hg w
    simp only [Pi.add_apply] at this
    simp only [Pi.sub_apply, Pi.add_apply]
    change _ - (_ + _) = _
    simp only [t']
    linarith
  rw [e]
  refine sub_mem (Lap_mem_H _ _ _ _) ⟨0, fun w hw => ?_⟩
  simp [hw, Lap]

lemma theta_closed (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (fun u w => ∃ a, src a = u ∧ src (rev a) = w) root v)
    (hsrc : ∀ a, src (next a) = src a) :
    ∀ t k, ∃ t', theta root src rev next hcyc t' = theta root src rev next hcyc t + k := by
  classical
  set θ := theta root src rev next hcyc
  set π := QuotientAddGroup.mk' (H root src rev)
  let Q : ((V → ℤ) ⧸ H root src rev) → Prop := fun k => ∀ t, ∃ t', θ t' = θ t + k
  have hQadd : ∀ k k', Q k → Q k' → Q (k + k') := by
    intro k k' hk hk' t
    obtain ⟨t1, h1⟩ := hk t
    obtain ⟨t2, h2⟩ := hk' t1
    exact ⟨t2, by rw [h2, h1, add_assoc]⟩
  have hQ0 : Q 0 := fun t => ⟨t, by simp⟩
  have hR : ∀ v, ∀ t, ∃ t', θ t' = θ t + π (fun w => if w = v then 1 else 0) := by
    intro v t
    obtain ⟨n, t', -, h⟩ := route_theta root src rev next hcyc hrev hconn hsrc v t
    exact ⟨t', h⟩
  have hQpos : ∀ v, Q (π (Pi.single v 1)) := by
    intro v
    have : (Pi.single v 1 : V → ℤ) = fun w => if w = v then 1 else 0 := by
      funext w; simp [Pi.single_apply]
    rw [this]; exact hR v
  have hQneg : ∀ v, Q (-π (Pi.single v 1)) := by
    intro v
    choose R hRs using hQpos v
    have hRinj : Function.Injective R := by
      intro a b hab
      apply theta_inj root src rev next hcyc hrev
      have h1 := hRs a
      have h2 := hRs b
      rw [hab] at h1
      exact add_right_cancel (h1.symm.trans h2)
    haveI : Finite (Trees root src rev) := by unfold Trees; infer_instance
    have hRsurj := Finite.injective_iff_surjective.1 hRinj
    intro t
    obtain ⟨t'', ht''⟩ := hRsurj t
    refine ⟨t'', ?_⟩
    have := hRs t''
    rw [ht''] at this
    rw [this]; abel
  have hQsingle : ∀ v (c : ℤ), Q (π (Pi.single v c)) := by
    intro v c
    induction c using Int.induction_on with
    | zero => simpa using hQ0
    | succ i ih =>
      rw [Pi.single_add, map_add]
      exact hQadd _ _ ih (hQpos v)
    | pred i ih =>
      rw [Pi.single_sub, map_sub, sub_eq_add_neg]
      exact hQadd _ _ ih (hQneg v)
  intro t k
  obtain ⟨d, rfl⟩ := QuotientAddGroup.mk'_surjective (H root src rev) k
  have hd : d = ∑ v, Pi.single v (d v) := (Finset.univ_sum_single d).symm
  rw [hd, map_sum]
  revert t
  refine Finset.induction_on (Finset.univ : Finset V) (by simpa using hQ0) ?_
  intro v s hv ih
  rw [Finset.sum_insert hv]
  exact hQadd _ _ (hQsingle v (d v)) ih

end Final

lemma bike_false {V A : Type*} [Fintype A] [DecidableEq V] (root : V) (src : A → V)
    (rev : A → A) : Bike root src rev (fun _ => false) :=
  ⟨rfl, fun v => by simp [signedCut, mark]⟩


end OMA.S_mo_97282

open OMA.S_mo_97282 in
theorem OMA.solution : type_of% @OMA.S_mo_97282.main := by
  intro V A _ _ _ root src rev next hrev hpair hconn hsrc hcyc
  classical
  have hinj := theta_inj root src rev next hcyc hrev
  have hcl := theta_closed root src rev next hcyc hrev hconn hsrc
  have hπ : ∀ x y : V → ℤ, QuotientAddGroup.mk' (H root src rev) x =
      QuotientAddGroup.mk' (H root src rev) y ↔ x - y ∈ H root src rev := fun x y => by
    simp only [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_iff_sub_mem]
  refine ⟨actOf (theta root src rev next hcyc) hinj hcl (QuotientAddGroup.mk' (H root src rev)),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro v t
    obtain ⟨n, t', hn, ht'⟩ := route_theta root src rev next hcyc hrev hconn hsrc v t
    refine ⟨n, ?_⟩
    rw [hn]
    have : t' = actOf (theta root src rev next hcyc) hinj hcl
        (QuotientAddGroup.mk' (H root src rev))
        (Multiplicative.ofAdd (fun w : V => if w = v then (1 : ℤ) else 0)) t :=
      hinj (by rw [actOf_spec (theta root src rev next hcyc) hinj hcl]; exact ht')
    rw [this]
  · intro t u
    obtain ⟨d, hd⟩ := QuotientAddGroup.mk'_surjective (H root src rev)
      (theta root src rev next hcyc u - theta root src rev next hcyc t)
    exact ⟨d, hinj (by rw [actOf_spec (theta root src rev next hcyc) hinj hcl, hd]; abel)⟩
  · intro d
    rw [show (1 : Equiv.Perm (Trees root src rev)) = actOf (theta root src rev next hcyc) hinj hcl
      (QuotientAddGroup.mk' (H root src rev)) (Multiplicative.ofAdd 0) by
        rw [ofAdd_zero, map_one], actOf_eq_iff]
    simp only [actOf_eq_iff, hπ, sub_zero]
    by_cases hT : Nonempty (Trees root src rev)
    · simp only [hT, forall_true_left]
      constructor
      · intro h; exact A3a root src rev d h
      · rintro ⟨s, hs, h⟩; exact A3b root src rev d s hs h
    · constructor
      · intro _; exact ⟨fun _ => false, bike_false root src rev, fun h => absurd h hT⟩
      · intro _ h; exact absurd h hT
  · intro s hs t
    rw [← A4 root src rev hrev hconn s hs]
    constructor
    · intro h
      have := congrArg (theta root src rev next hcyc) h
      rw [actOf_spec (theta root src rev next hcyc) hinj hcl] at this
      have h0 : QuotientAddGroup.mk' (H root src rev) (halfCut src rev s) =
          QuotientAddGroup.mk' (H root src rev) 0 := by
        rw [map_zero]; exact add_eq_left.1 this
      simpa using (hπ _ _).1 h0
    · intro h
      apply hinj
      rw [actOf_spec (theta root src rev next hcyc) hinj hcl]
      have h0 := (hπ (halfCut src rev s) 0).2 (by simpa using h)
      rw [h0, map_zero, add_zero]
  · intro s u hs hu
    obtain ⟨hb, hm⟩ := A5 root src rev s u hs hu
    refine ⟨hb, ?_⟩
    rw [← map_mul, ← ofAdd_add, actOf_eq_iff]
    intro _
    exact (hπ _ _).2 hm

