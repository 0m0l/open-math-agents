import OMAReductions.R_oeis_a133568_R1

-- Reduction of oeis-a133568.R1.H2. Credit: @qtyan0721
-- Follows the extension question of @Air-crypto (#175852).
-- See also LTS notes 2714605, 2714609, 2714681. The specialization
-- difficulty was pointed out in notes 1739669 and 2171381.

namespace OMA.R_oeis_a133568_R1_H2_R1
open OMA.S_oeis_a133568 Filter Finset

/-- Exclude accidental inverse pairs on distinct supports covering all inputs. -/
def H1 : Prop := ∀ n ≥ 5, ∀ r : Fin n → ℕ, IsRow r →
  ∀ s t x y, Evaluates r s x → Evaluates r t y →
    s ∪ t = univ → x * y = 1 → s = t

/-- An inverse pair on full support must already come from a genuine quotient. -/
def H2 : Prop := ∀ n ≥ 5, ∀ r : Fin n → ℕ, IsRow r →
  ∀ x y, Evaluates r univ x → Evaluates r univ y → x * y = 1 →
    ∃ s t p q, Disjoint s t ∧ Evaluates r s p ∧ Evaluates r t q ∧ q ≠ 0 ∧ x = p / q

/-- Algebraic transfer, independent of lexicographic order and the cutoff.
R s x a b c d relates a value x at w to a matrix of a fractional linear
function of one indeterminate over r, with exact support s. The last
clause compares just the two columns, the two rows, and the scale in
the diagonal and anti-diagonal cases. No evaluation point is requested. -/
def H3 : Prop := ∀ (n : ℕ) (r : Fin n → ℕ), (∀ i, 0 < r i) →
  (∀ v : Fin n → ℕ, (∀ i, 0 < v i) → resultCount v ≤ resultCount r) →
  (∀ s t x y, Evaluates r s x → Evaluates r t y → s ∪ t = univ → x*y = 1 →
    ∃ i j p q, Disjoint i j ∧ Evaluates r i p ∧ Evaluates r j q ∧ q ≠ 0 ∧ x = p/q) →
  ∀ w : Fin (n+1) → ℕ, (∀ i, 0 < w i) →
  ∃ R : Finset (Fin (n+1)) → ℚ → ℚ → ℚ → ℚ → ℚ → Prop,
  (∀ i : Fin n, R {i.castSucc} (w i.castSucc) 0 (r i) 0 1) ∧
  R {Fin.last n} (w (Fin.last n)) 1 0 0 1 ∧
  (∀ s t x y a b c d e f g h, Disjoint s t → R s x a b c d → R t y e f g h →
    R (s ∪ t) (x+y) (a*h+b*g+c*f+d*e) (b*h+d*f) (c*h+d*g) (d*h) ∧
    R (s ∪ t) (x-y) (a*h+b*g-c*f-d*e) (b*h-d*f) (c*h+d*g) (d*h) ∧
    R (s ∪ t) (x*y) (a*f+b*e) (b*f) (c*h+d*g) (d*h) ∧
    (y ≠ 0 → R (s ∪ t) (x/y) (a*h+b*g) (b*h) (c*f+d*e) (d*f))) ∧
  (∀ s x a b c d, R s x a b c d → (c ≠ 0 ∨ d ≠ 0) ∧ (a*d ≠ b*c ∨ a = 0 ∧ c = 0)) ∧
  (∀ s t x y a b c d e f g h, R s x a b c d → R t y e f g h →
    a*g = c*e → b*h = d*f → a*f = b*e → c*h = d*g →
    (b = 0 → c = 0 → a*h = d*e) → (a = 0 → d = 0 → b*g = c*f) → x = y)

/-- A finite closure bound using disjointness, with no size estimate needed. -/
theorem finite_results {m : ℕ} (v : Fin m → ℕ) :
    {x : ℚ | ∃ s, Evaluates v s x}.Finite := by
  have pos {s x} (h : Evaluates v s x) : 0 < s.card := by
    induction h with
    | input i => simp
    | add hd _ _ ha hb | sub hd _ _ ha hb | mul hd _ _ ha hb | div hd _ _ _ ha hb =>
      rw [card_union_of_disjoint hd]
      omega
  have cover (k : ℕ) : ∃ A : Set ℚ, A.Finite ∧
      ∀ s x, Evaluates v s x → s.card ≤ k → x ∈ A := by
    induction k with
    | zero =>
      exact ⟨∅,Set.finite_empty,fun s x e l => False.elim ((pos e).not_ge l)⟩
    | succ k ih =>
      obtain ⟨A,hA,h⟩ := ih
      let B := A ×ˢ A
      have hb : B.Finite := hA.prod hA
      refine ⟨Set.range (fun i => (v i : ℚ)) ∪
        ((fun z : ℚ × ℚ => z.1 + z.2) '' B ∪ (fun z : ℚ × ℚ => z.1 - z.2) '' B ∪
        (fun z : ℚ × ℚ => z.1 * z.2) '' B ∪ (fun z : ℚ × ℚ => z.1 / z.2) '' B),
        (Set.finite_range _).union ((((hb.image _).union (hb.image _)).union
          (hb.image _)).union (hb.image _)), ?_⟩
      have pair {s t x y} (hd : Disjoint s t) (e : Evaluates v s x)
          (f : Evaluates v t y) (l : (s ∪ t).card ≤ k+1) : (x,y) ∈ B := by
        rw [card_union_of_disjoint hd] at l
        have := pos e
        have := pos f
        exact ⟨h _ _ e (by omega),h _ _ f (by omega)⟩
      intro s x e l
      cases e with
      | input i => exact Or.inl ⟨i,rfl⟩
      | add hd u v => exact Or.inr (Or.inl (Or.inl (Or.inl ⟨_,pair hd u v l,rfl⟩)))
      | sub hd u v => exact Or.inr (Or.inl (Or.inl (Or.inr ⟨_,pair hd u v l,rfl⟩)))
      | mul hd u v => exact Or.inr (Or.inl (Or.inr ⟨_,pair hd u v l,rfl⟩))
      | div hd _ u v => exact Or.inr (Or.inr ⟨_,pair hd u v l,rfl⟩)
  obtain ⟨A,ha,h⟩ := cover m
  exact ha.subset fun x ⟨s,hs⟩ => h s x hs (by simpa using card_le_univ s)

/-- Three distinct samples suffice for a quadratic identity. -/
theorem three_points {A B C u v w : ℚ} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (hu : A*u^2+B*u+C = 0) (hv : A*v^2+B*v+C = 0) (hw : A*w^2+B*w+C = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have h : (u-v)*(A*(u+v)+B) = 0 := by linear_combination hu - hv
  have i : (v-w)*(A*(v+w)+B) = 0 := by linear_combination hv - hw
  have j := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr huv)
  have k := (mul_eq_zero.mp i).resolve_left (sub_ne_zero.mpr hvw)
  have l : (u-w)*A = 0 := by linear_combination j - k
  have ha := (mul_eq_zero.mp l).resolve_left (sub_ne_zero.mpr huw)
  subst A
  simp at j
  subst B
  simpa using hu

theorem frequent_quadratic {A B C : ℚ}
    (h : ∃ᶠ k : ℕ in atTop, A*(k:ℚ)^2+B*k+C = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  obtain ⟨u,hu⟩ := h.exists
  obtain ⟨v,hv,huv⟩ := (h.and_eventually (eventually_gt_atTop u)).exists
  obtain ⟨w,hw,hvw⟩ := (h.and_eventually (eventually_gt_atTop v)).exists
  exact three_points (Nat.cast_lt.mpr huv).ne (Nat.cast_lt.mpr hvw).ne
    (Nat.cast_lt.mpr (huv.trans hvw)).ne hu hv hw

theorem regular {c d : ℚ} (h : c ≠ 0 ∨ d ≠ 0) :
    ∀ᶠ k : ℕ in atTop, c*(k:ℚ)+d ≠ 0 := by
  by_contra bad
  have q : ∃ᶠ k : ℕ in atTop, (0:ℚ)*(k:ℚ)^2+c*k+d = 0 := by
    simpa using (not_eventually.mp bad)
  obtain ⟨_,hc,hd⟩ := frequent_quadratic q
  exact h.elim (fun t => t hc) (fun t => t hd)

/-- Recover column, row and exceptional scale comparisons from the three
cross coefficients. A constant profile is stored with zero first column. -/
theorem minors {a b c d e f g h : ℚ}
    (m : a*d ≠ b*c ∨ a = 0 ∧ c = 0) (m' : e*h ≠ f*g ∨ e = 0 ∧ g = 0)
    (reg : c ≠ 0 ∨ d ≠ 0) (reg' : g ≠ 0 ∨ h ≠ 0)
    (p : a*g-c*e = 0) (q : a*h+b*g-c*f-d*e = 0) (u : b*h-d*f = 0) :
    a*g = c*e ∧ b*h = d*f ∧ a*f = b*e ∧ c*h = d*g ∧
      (b = 0 → c = 0 → a*h = d*e) ∧ (a = 0 → d = 0 → b*g = c*f) := by
  refine ⟨sub_eq_zero.mp p, sub_eq_zero.mp u, ?_⟩
  rcases m with k | ⟨ha,hc⟩
  · have l : (a*d-b*c)*(a*f-b*e) = 0 := by
      linear_combination a*b*q - a^2*u - b^2*p
    have r : (a*d-b*c)*(c*h-d*g) = 0 := by
      linear_combination c*d*q - c^2*u - d^2*p
    refine ⟨sub_eq_zero.mp ((mul_eq_zero.mp l).resolve_left (sub_ne_zero.mpr k)),
      sub_eq_zero.mp ((mul_eq_zero.mp r).resolve_left (sub_ne_zero.mpr k)), ?_, ?_⟩
    · rintro rfl rfl
      simpa [sub_eq_zero] using q
    · rintro rfl rfl
      simpa [sub_eq_zero] using q
  · subst a
    subst c
    have hd : d ≠ 0 := reg.resolve_left (not_not.mpr rfl)
    have z : d*(e*h-f*g) = 0 := by linear_combination g*u - h*q
    obtain ⟨rfl,rfl⟩ := m'.resolve_left (not_not.mpr
      (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left hd)))
    simp

/-- Two linear factors at a binary node cannot both use the last input. -/
theorem lin_product {a b c d z : ℚ} (hz : a = 0 ∨ c = 0) :
    (a*z+b)*(c*z+d) = (a*d+b*c)*z+b*d := by
  rcases hz with rfl | rfl <;> ring

theorem fraction_rules {a b c d e f g h z : ℚ}
    (left : c*z+d ≠ 0) (right : g*z+h ≠ 0)
    (sep : (a = 0 ∧ c = 0) ∨ (e = 0 ∧ g = 0)) :
    let x := (a*z+b)/(c*z+d)
    let y := (e*z+f)/(g*z+h)
    x+y = ((a*h+b*g+c*f+d*e)*z+(b*h+d*f))/((c*h+d*g)*z+d*h) ∧
    x-y = ((a*h+b*g-c*f-d*e)*z+(b*h-d*f))/((c*h+d*g)*z+d*h) ∧
    x*y = ((a*f+b*e)*z+b*f)/((c*h+d*g)*z+d*h) ∧
    x/y = ((a*h+b*g)*z+b*h)/((c*f+d*e)*z+d*f) := by
  dsimp only
  have ag : a = 0 ∨ g = 0 := sep.imp And.left And.right
  have cg : c = 0 ∨ g = 0 := sep.imp And.right And.right
  have ae : a = 0 ∨ e = 0 := sep.imp And.left And.left
  have ce : c = 0 ∨ e = 0 := sep.imp And.right And.left
  refine ⟨?_,?_,?_,?_⟩
  · rw [div_add_div _ _ left right,
      lin_product ag,lin_product ce,lin_product cg]
    congr 1
    ring
  · rw [div_sub_div _ _ left right,
      lin_product ag,lin_product ce,lin_product cg]
    congr 1
    ring
  · rw [div_mul_div_comm,lin_product ae,lin_product cg]
  · rw [div_div_div_eq,lin_product ag,lin_product ce]

theorem enough_samples {a b c d e f g h : ℚ}
    (reg : c ≠ 0 ∨ d ≠ 0) (reg' : g ≠ 0 ∨ h ≠ 0)
    (freq : ∃ᶠ k : ℕ in atTop, (a*k+b)/(c*k+d) = (e*k+f)/(g*k+h)) :
    a*g-c*e = 0 ∧ a*h+b*g-c*f-d*e = 0 ∧ b*h-d*f = 0 := by
  apply frequent_quadratic
  apply (freq.and_eventually ((regular reg).and (regular reg'))).mono
  rintro k ⟨hk, l, r⟩
  have := (div_eq_div_iff l r).mp hk
  linear_combination this

/- Once the algebraic transfer is available, even a noncanonical maximizer
   passing the full-union test works for every sufficiently large integer. -/
set_option maxHeartbeats 1600000 in
theorem tail_maximal (h₃ : H3) (n : ℕ) (r : Fin n → ℕ)
    (pos : ∀ i, 0 < r i)
    (maximal : ∀ v : Fin n → ℕ, (∀ i, 0 < v i) → resultCount v ≤ resultCount r)
    (invtest : ∀ s t x y, Evaluates r s x → Evaluates r t y → s ∪ t = univ → x*y = 1 →
      ∃ i j p q, Disjoint i j ∧ Evaluates r i p ∧ Evaluates r j q ∧ q ≠ 0 ∧ x = p/q) :
    ∀ᶠ k : ℕ in atTop, (∀ i, 0 < Fin.lastCases k r i) ∧
      ∀ t : Fin (n+1) → ℕ, (∀ i, 0 < t i) →
        resultCount t ≤ resultCount (Fin.lastCases k r) := by
  classical
  obtain ⟨w,hw⟩ := A133568.row_exists (n+1)
  obtain ⟨R,old,last,ops,good,decode⟩ :=
    h₃ n r pos maximal invtest w hw.1
  let V (k : ℕ) : Fin (n+1) → ℕ := Fin.lastCases k r
  have derive : ∀ s x, Evaluates w s x →
      ∃ a b c d, R s x a b c d ∧ (Fin.last n ∉ s → a = 0 ∧ c = 0) ∧
        ∀ᶠ k : ℕ in atTop, Evaluates (V k) s ((a*k+b)/(c*k+d)) := by
    intro s x hx
    induction hx with
    | input i =>
      induction i using Fin.lastCases with
      | last =>
        refine ⟨1,0,0,1,last,by simp, Eventually.of_forall ?_⟩
        intro k
        simpa [V] using Evaluates.input (values := V k) (Fin.last n)
      | cast i =>
        refine ⟨0,r i,0,1,old i,by simp, Eventually.of_forall ?_⟩
        intro k
        simpa [V] using Evaluates.input (values := V k) i.castSucc
    | @add s t x y hd _ _ ih jh =>
      obtain ⟨a,b,c,d,ha,sa,va⟩ := ih
      obtain ⟨e,f,g,h,hb,sb,vb⟩ := jh
      have ho := (ops _ _ _ _ _ _ _ _ _ _ _ _ hd ha hb).1
      refine ⟨_,_,_,_,ho,?_,?_⟩
      · intro hm
        have la := sa (fun h => hm (mem_union_left _ h))
        have lb := sb (fun h => hm (mem_union_right _ h))
        simp [la.1,la.2,lb.1,lb.2]
      · have sep : (a = 0 ∧ c = 0) ∨ (e = 0 ∧ g = 0) := by
          by_cases hs : Fin.last n ∈ s
          · exact Or.inr (sb (disjoint_left.mp hd hs))
          · exact Or.inl (sa hs)
        filter_upwards [va,vb,regular (good _ _ _ _ _ _ ha).1,
          regular (good _ _ _ _ _ _ hb).1] with k ua ub l v
        rw [← (fraction_rules l v sep).1]
        exact Evaluates.add hd ua ub
    | @sub s t x y hd _ _ ih jh =>
      obtain ⟨a,b,c,d,ha,sa,va⟩ := ih
      obtain ⟨e,f,g,h,hb,sb,vb⟩ := jh
      have ho := (ops _ _ _ _ _ _ _ _ _ _ _ _ hd ha hb).2.1
      refine ⟨_,_,_,_,ho,?_,?_⟩
      · intro hm
        have la := sa (fun h => hm (mem_union_left _ h))
        have lb := sb (fun h => hm (mem_union_right _ h))
        simp [la.1,la.2,lb.1,lb.2]
      · have sep : (a = 0 ∧ c = 0) ∨ (e = 0 ∧ g = 0) := by
          by_cases hs : Fin.last n ∈ s
          · exact Or.inr (sb (disjoint_left.mp hd hs))
          · exact Or.inl (sa hs)
        filter_upwards [va,vb,regular (good _ _ _ _ _ _ ha).1,
          regular (good _ _ _ _ _ _ hb).1] with k ua ub l v
        rw [← (fraction_rules l v sep).2.1]
        exact Evaluates.sub hd ua ub
    | @mul s t x y hd _ _ ih jh =>
      obtain ⟨a,b,c,d,ha,sa,va⟩ := ih
      obtain ⟨e,f,g,h,hb,sb,vb⟩ := jh
      have ho := (ops _ _ _ _ _ _ _ _ _ _ _ _ hd ha hb).2.2.1
      refine ⟨_,_,_,_,ho,?_,?_⟩
      · intro hm
        have la := sa (fun h => hm (mem_union_left _ h))
        have lb := sb (fun h => hm (mem_union_right _ h))
        simp [la.1,la.2,lb.1,lb.2]
      · have sep : (a = 0 ∧ c = 0) ∨ (e = 0 ∧ g = 0) := by
          by_cases hs : Fin.last n ∈ s
          · exact Or.inr (sb (disjoint_left.mp hd hs))
          · exact Or.inl (sa hs)
        filter_upwards [va,vb,regular (good _ _ _ _ _ _ ha).1,
          regular (good _ _ _ _ _ _ hb).1] with k ua ub l v
        rw [← (fraction_rules l v sep).2.2.1]
        exact Evaluates.mul hd ua ub
    | @div s t x y hd ny _ _ ih jh =>
      obtain ⟨a,b,c,d,ha,sa,va⟩ := ih
      obtain ⟨e,f,g,h,hb,sb,vb⟩ := jh
      have ho := (ops _ _ _ _ _ _ _ _ _ _ _ _ hd ha hb).2.2.2 ny
      refine ⟨_,_,_,_,ho,?_,?_⟩
      · intro hm
        have la := sa (fun h => hm (mem_union_left _ h))
        have lb := sb (fun h => hm (mem_union_right _ h))
        simp [la.1,la.2,lb.1,lb.2]
      · have sep : (a = 0 ∧ c = 0) ∨ (e = 0 ∧ g = 0) := by
          by_cases hs : Fin.last n ∈ s
          · exact Or.inr (sb (disjoint_left.mp hd hs))
          · exact Or.inl (sa hs)
        filter_upwards [va,vb,regular (good _ _ _ _ _ _ ha).1,
          regular (good _ _ _ _ _ _ hb).1,regular (good _ _ _ _ _ _ ho).1] with k ua ub l v nn
        rw [← (fraction_rules l v sep).2.2.2]
        have en : e*(k:ℚ)+f ≠ 0 := by
          intro he
          apply nn
          rw [← lin_product (sep.imp And.right And.left),he,mul_zero]
        exact Evaluates.div hd (div_ne_zero en v) ua ub
  let W : Set ℚ := {x | ∃ s, Evaluates w s x}
  let _ : Finite W := Set.finite_coe_iff.mpr (finite_results w)
  choose S hS using fun x : W => x.property
  choose a b c d hrx using fun x : W => derive _ _ (hS x)
  let f (k : ℕ) (x : W) := (a x*k+b x)/(c x*k+d x)
  have valid : ∀ᶠ k in atTop, ∀ x : W, Evaluates (V k) (S x) (f k x) :=
    eventually_all.mpr fun x => (hrx x).2.2
  have inject : ∀ᶠ k in atTop, ∀ x y : W, f k x = f k y → x = y := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
    by_cases eq : x = y
    · exact Eventually.of_forall fun _ _ => eq
    by_contra bad
    have fq : ∃ᶠ k in atTop, f k x = f k y :=
      (not_eventually.mp bad).mono (fun k hk => of_not_not (fun ne => hk (fun e => (ne e).elim)))
    have hx := good _ _ _ _ _ _ (hrx x).1
    have hy := good _ _ _ _ _ _ (hrx y).1
    obtain ⟨p,q,u⟩ := enough_samples hx.1 hy.1 fq
    obtain ⟨l₁,l₂,l₃,l₄,l₅,l₆⟩ := minors hx.2 hy.2 hx.1 hy.1 p q u
    exact eq (Subtype.ext (decode _ _ _ _ _ _ _ _ _ _ _ _
      (hrx x).1 (hrx y).1 l₁ l₂ l₃ l₄ l₅ l₆))
  filter_upwards [valid,inject,eventually_gt_atTop (0 : ℕ)] with k hv hi hk
  constructor
  · intro i
    induction i using Fin.lastCases with
    | last => simpa using hk
    | cast j => simpa using pos j
  intro t ht
  refine ((hw.2 t ht).1).trans ?_
  let U : Set ℚ := {x | ∃ s, Evaluates (V k) s x}
  let _ : Finite U := Set.finite_coe_iff.mpr (finite_results (V k))
  let F : W → U := fun x => ⟨f k x,S x,hv x⟩
  have hinj : Function.Injective F := fun x y e => hi x y (congrArg Subtype.val e)
  have line := Nat.card_le_card_of_injective F hinj
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at line
  exact line

theorem main : H1 → H2 → H3 → OMA.R_oeis_a133568_R1.H2 := by
  intro h₁ h₂ h₃ n hn r hr
  refine (tail_maximal h₃ n r hr.1 (fun v hv => (hr.2 v hv).1) ?_).exists
  intro s t x y ex ey cov inv
  have eq := h₁ n hn r hr s t x y ex ey cov inv
  subst t
  rw [union_idempotent] at cov
  subst s
  exact h₂ n hn r hr x y ex ey inv

end OMA.R_oeis_a133568_R1_H2_R1
