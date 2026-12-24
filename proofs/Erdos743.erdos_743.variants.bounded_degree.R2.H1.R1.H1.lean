import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R1
/- Proof of the bounded-degree packing step by Rafael Jerônimo de Lima e Silva
(@rafajero) with Codex. H1 from @science-prince via @hackoria (#299397),
based on @hackoria (#10811). -/
namespace StarMix
open Finset
variable {V : Type} [Fintype V]
theorem twoStep (P : V → V → ℝ) (h : ℝ) (k : ℕ)
    (h0 : 0 ≤ h) (pos : ∀ x y, 0 ≤ P x y)
    (paths : ∀ x y, ∃ S : Finset V, k ≤ S.card ∧ ∀ z ∈ S, h ≤ P x z ∧ h ≤ P z y)
    (x y : V) : k * (h*h) ≤ ∑ z, P x z * P z y := by
  obtain ⟨S,hS,hp⟩ := paths x y
  calc
    _ ≤ (S.card : ℝ) * (h*h) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (mul_nonneg h0 h0)
    _ = ∑ _z ∈ S, h*h := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ z ∈ S, P x z * P z y := sum_le_sum fun z hz =>
      mul_le_mul (hp z hz).1 (hp z hz).2 h0 (pos _ _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun _ _ _ => mul_nonneg (pos _ _) (pos _ _))
end StarMix
namespace StarEdge
open Finset
open scoped Classical
variable {Ω V : Type} [Fintype Ω]
noncomputable def mass (p : Ω → ℝ) (E : Ω → Prop) : ℝ :=
  ∑ w, if E w then p w else 0
theorem mono {p : Ω → ℝ} (hp : ∀ w, 0 ≤ p w) {E F : Ω → Prop}
    (h : ∀ w, E w → F w) : mass p E ≤ mass p F := by
  unfold mass
  refine sum_le_sum fun w _ => ?_
  by_cases e : E w
  · simp [e,h w e]
  simp [e]
  split <;> simp [hp]
theorem nonneg {p : Ω → ℝ} (hp : ∀ w, 0 ≤ p w) (E : Ω → Prop) : 0 ≤ mass p E := by
  refine sum_nonneg fun w _ => ?_
  split <;> simp [hp]
theorem cover {I : Type} {p : Ω → ℝ} (hp : ∀ w, 0 ≤ p w) (s : Finset I)
    (A : Ω → Prop) (B : I → Ω → Prop) (h : ∀ w, A w → ∃ i ∈ s, B i w) :
    mass p A ≤ ∑ i ∈ s, mass p (B i) := by
  unfold mass
  rw [sum_comm (s := s)]
  apply sum_le_sum
  intro w _
  have pos (i) (_ : i ∈ s) : 0 ≤ (if B i w then p w else 0) := by
    split <;> simp [hp]
  split
  next hw =>
    obtain ⟨i,hi,he⟩ := h w hw
    simpa only [if_pos he] using single_le_sum pos hi
  exact sum_nonneg pos
def Past {T : Type} (X : ℕ → Ω → V) (i : ℕ) (u : Ω → T) : Prop :=
  ∀ w z, (∀ j < i, X j w = X j z) → u w = u z
def Cap (p : Ω → ℝ) (X : ℕ → Ω → V) (l : ℕ) (r : ℝ) : Prop :=
  ∀ i < l, ∀ (E : Ω → Prop) (u : Ω → V), Past X i E → Past X i u →
    mass p (fun w => E w ∧ X i w = u w) ≤ mass p E * r
def pin (X : ℕ → Ω → V) (s : Finset ℕ) (u : ℕ → Ω → V) (w : Ω) : Prop :=
  ∀ i ∈ s, X i w = u i w
variable {p : Ω → ℝ} {X : ℕ → Ω → V} {l : ℕ} {r : ℝ}
theorem predict (hp : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (hr : 0 ≤ r) (cap : Cap p X l r) (s : Finset ℕ)
    (hs : s ⊆ range l) (u : ℕ → Ω → V) (hu : ∀ i ∈ s, Past X i (u i)) :
    mass p (pin X s u) ≤ r^s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp [mass,pin,total]
  | insert i s h ih =>
    have sub : s ⊆ range l := (subset_insert _ _).trans hs
    have hl := mem_range.mp (hs (mem_insert_self _ _))
    have hne : i ∉ s := fun he => (h _ he).false
    have vis : Past X i (pin X s u) := by
      intro w z agree
      apply propext
      have t (j) (hj : j ∈ s) : X j w = u j w ↔ X j z = u j z := by
        have hj' := h j hj
        rw [agree j hj',hu j (mem_insert_of_mem hj) w z
          (fun a ha => agree a (ha.trans hj'))]
      exact ⟨fun a j hj => (t j hj).mp (a j hj),fun a j hj => (t j hj).mpr (a j hj)⟩
    rw [card_insert_of_notMem hne,pow_succ]
    refine le_trans (mono hp ?_) ((cap i hl _ _ vis (hu i (mem_insert_self _ _))).trans
      (mul_le_mul_of_nonneg_right (ih sub (fun j hj => hu j (mem_insert_of_mem hj))) hr))
    exact fun _ e => ⟨fun j hj => e j (mem_insert_of_mem hj),e i (mem_insert_self _ _)⟩
def fixed (X : ℕ → Ω → V) (s : Finset ℕ) (a : ℕ → V) : Ω → Prop :=
  pin X s (fun i _ => a i)
theorem fixed_bound (hp : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (hr : 0 ≤ r) (cap : Cap p X l r) (s : Finset ℕ) (hs : s ⊆ range l) (a : ℕ → V) :
    mass p (fixed X s a) ≤ r^s.card :=
  predict hp total hr cap s hs _ (fun _ _ _ _ _ => rfl)
theorem extra (hp : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (hr : 0 ≤ r) (cap : Cap p X l r) (s : Finset ℕ) (hs : s ⊆ range l) (a : ℕ → V)
    (i : ℕ) (hi : i < l) (fresh : i ∉ s) (u : Ω → V) (hu : Past X i u) :
    mass p (fun w => fixed X s a w ∧ X i w = u w) ≤ r^s.card * r := by
  let f := fun j w => if j = i then u w else a j
  have vis (j) (_ : j ∈ insert i s) : Past X j (f j) := by
    by_cases h : j = i
    · simpa [f,h] using hu
    simp only [f,if_neg h]
    exact fun _ _ _ => rfl
  have b := predict hp total hr cap _ (insert_subset (mem_range.mpr hi) hs) f vis
  rw [card_insert_of_notMem fresh,pow_succ] at b
  apply le_trans (mono hp ?_) b
  rintro w ⟨h,e⟩ j hj
  rcases mem_insert.mp hj with rfl|hj'
  · simpa [f] using e
  have hji : j ≠ i := by rintro rfl; contradiction
  simpa [f,hji] using h j hj'
def clash (X : ℕ → Ω → V) (l : ℕ) (w : Ω) : Prop :=
  ∃ i < l, ∃ j < i, X i w = X j w
theorem one_clash (hp : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (hr : 0 ≤ r) (cap : Cap p X l r) (s : Finset ℕ) (hs : s ⊆ range l) (a : ℕ → V)
    (inj : Set.InjOn a ↑s) (i j : ℕ) (hi : i < l) (hj : j < i) :
    mass p (fun w => fixed X s a w ∧ X i w = X j w) ≤ r^s.card * r := by
  by_cases e : i ∈ s
  · by_cases g : j ∈ s
    · have h (w) : ¬ (fixed X s a w ∧ X i w = X j w) := by
        rintro ⟨b,c⟩
        exact hj.ne (inj g e ((b j g).symm.trans (c.symm.trans (b i e))))
      simpa [mass,h] using (show 0 ≤ r^s.card * r by positivity)
    apply le_trans (mono hp ?_) (extra hp total hr cap s hs a j (hj.trans hi) g
      (fun _ => a i) (fun _ _ _ => rfl))
    exact fun w b => ⟨b.1,b.2.symm.trans (b.1 i e)⟩
  exact extra hp total hr cap s hs a i hi e (X j) (fun _ _ he => he j hj)
noncomputable def pairs (l : ℕ) : ℝ := ∑ i ∈ range l, (i : ℝ)
theorem pairs_eq (l : ℕ) : 2 * pairs l = (l : ℝ) * (l - 1 : ℝ) := by
  induction l with
  | zero => simp [pairs]
  | succ l ih =>
    unfold pairs at *
    rw [sum_range_succ]
    push_cast
    linarith
theorem collide (hp : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (hr : 0 ≤ r) (cap : Cap p X l r) (s : Finset ℕ) (hs : s ⊆ range l) (a : ℕ → V)
    (inj : Set.InjOn a ↑s) :
    mass p (fun w => fixed X s a w ∧ clash X l w) ≤ pairs l * (r^s.card * r) := by
  let B := fun i w => fixed X s a w ∧ ∃ j < i, X i w = X j w
  unfold pairs
  rw [sum_mul]
  refine (cover hp (range l) _ B ?_).trans (sum_le_sum ?_)
  · rintro w ⟨h,i,hi,c⟩
    exact ⟨i,mem_range.mpr hi,h,c⟩
  intro i hi
  have hu : mass p (B i) ≤ ∑ j ∈ range i,
      mass p (fun w => fixed X s a w ∧ X i w = X j w) := by
    apply cover hp
    rintro w ⟨h,j,hj,c⟩
    exact ⟨j,mem_range.mpr hj,h,c⟩
  refine hu.trans ?_
  simpa only [card_range,nsmul_eq_mul] using sum_le_card_nsmul (range i)
    (fun j => mass p (fun w => fixed X s a w ∧ X i w = X j w)) (r^s.card * r)
    (fun j hj => one_clash hp total hr cap s hs a inj i j (mem_range.mp hi) (mem_range.mp hj))
theorem collision_bound (hp : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (hr : 0 ≤ r) (cap : Cap p X l r) :
    mass p (clash X l) ≤ pairs l * r := by
  by_cases hv : Nonempty V
  · let a : ℕ → V := fun _ => Classical.choice hv
    simpa [fixed,pin,mass] using collide hp total hr cap ∅ (empty_subset _) a (by simp)
  have : IsEmpty Ω := ⟨fun w => hv ⟨X 0 w⟩⟩
  simp at total
noncomputable def accepted (p : Ω → ℝ) (F E : Ω → Prop) :=
  (mass p E - mass p (fun w => E w ∧ F w)) / (1 - mass p F)
theorem split_mass (p : Ω → ℝ) (F E : Ω → Prop) :
    mass p (fun w => E w ∧ ¬ F w) + mass p (fun w => E w ∧ F w) = mass p E := by
  unfold mass
  rw [← sum_add_distrib]
  exact sum_congr rfl fun w _ => by by_cases h : F w <;> simp [h]
theorem conditional (total : ∑ w, p w = 1) (F E : Ω → Prop) :
    accepted p F E = mass p (fun w => E w ∧ ¬ F w) / mass p (fun w => ¬ F w) := by
  have q : mass p (fun w => ¬ F w) + mass p F = 1 := by
    have h1 : mass p (fun _ => True) = 1 := by simp [mass,total]
    simpa only [true_and,h1] using split_mass p F (fun _ => True)
  unfold accepted
  rw [← eq_sub_of_add_eq (split_mass p F E),← eq_sub_of_add_eq q]
theorem reject_cost (b t x y q : ℝ) (hb : 0 ≤ b) (hs : b < 1) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hxt : x ≤ t) (hy : 0 ≤ y) (hyb : y ≤ t*b)
    (hq : 0 ≤ q) (hqb : q ≤ b) :
    |(x-y)/(1-q) - x| ≤ t*b/(1-b) := by
  have d : 0 < 1-q := by linarith
  rw [div_sub' d.ne',abs_div,abs_of_pos d]
  apply le_trans _ (div_le_div_of_nonneg_left (mul_nonneg ht hb) (by linarith)
    (show 1-b ≤ 1-q by linarith))
  apply div_le_div_of_nonneg_right _ d.le
  have h := mul_le_mul hxt hqb hq ht
  have := mul_nonneg hx hq
  rw [abs_le]
  constructor <;> nlinarith
theorem pins_after_rejection (hp : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (hr : 0 ≤ r) (cap : Cap p X l r) (small : pairs l * r < 1)
    (s : Finset ℕ) (hs : s ⊆ range l) (a : ℕ → V) (inj : Set.InjOn a ↑s) :
    0 < mass p (fun w => ¬ clash X l w) ∧
    |accepted p (clash X l) (fixed X s a) - mass p (fixed X s a)| ≤
      r^s.card * (pairs l * r) / (1 - pairs l * r) := by
  have h := collision_bound hp total hr cap
  have hsuc : mass p (fun w => ¬ clash X l w) + mass p (clash X l) = 1 := by
    have h1 : mass p (fun _ => True) = 1 := by simp [mass,total]
    simpa only [true_and,h1] using split_mass p (clash X l) (fun _ => True)
  have hq := nonneg hp (clash X l)
  refine ⟨by linarith,reject_cost _ _ _ _ _ (hq.trans h) small (pow_nonneg hr _)
    (nonneg hp _) (fixed_bound hp total hr cap s hs a) (nonneg hp _) ?_ hq h⟩
  exact (collide hp total hr cap s hs a inj).trans (by apply le_of_eq; ring)
theorem edge_after_rejection (hp : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (hr : 0 ≤ r) (cap : Cap p X l r) (small : pairs l * r < 1)
    (i j : ℕ) (hi : i < l) (hj : j < l) (ne : i ≠ j) (x y : V) (xy : x ≠ y) :
    let E := fun w => X i w = x ∧ X j w = y
    |accepted p (clash X l) E - mass p E| ≤
      r^2 * (pairs l * r) / (1 - pairs l * r) := by
  let a := fun z => if z = i then x else y
  have sub : ({i,j} : Finset ℕ) ⊆ range l := by
    simp [insert_subset_iff,hi,hj]
  have inj : Set.InjOn a ↑({i,j} : Finset ℕ) := by
    intro z hz w hw e
    simp only [mem_coe,mem_insert,mem_singleton] at hz hw
    rcases hz with rfl|rfl <;> rcases hw with rfl|rfl <;>
      simp_all only [a,if_true,if_neg ne.symm,Ne.symm xy]
  have eq : fixed X {i,j} a = fun w => X i w = x ∧ X j w = y := by
    funext w
    simp [fixed,pin,a,ne.symm]
  have h := (pins_after_rejection hp total hr cap small _ sub a inj).2
  rw [eq] at h
  simpa [ne] using h
theorem local_survival (u v both a e j : ℝ) (hu : |u-a| ≤ e) (hv : |v-a| ≤ e)
    (h : 0 ≤ both) (hj : both ≤ j) :
    |(1-u-v+both) - (1-a)^2| ≤ 2*e + max j (a^2) := by
  rw [abs_le] at hu hv ⊢
  have h1 := le_max_left j (a^2)
  have h2 := le_max_right j (a^2)
  constructor <;> nlinarith [sq_nonneg a]
theorem tree_total {I : Type} (s : Finset I) (P Q e : I → ℝ)
    (D m₀ killed : ℝ)
    (localP : ∀ i ∈ s, |P i - 1/(D*m₀^2)| ≤ e i)
    (localQ : ∀ i ∈ s, |Q i - 1/(D*m₀^2)| ≤ e i)
    (hk : 0 ≤ killed) :
    |((∑ i ∈ s, (P i + Q i)) - killed) - 2*s.card/(D*m₀^2)| ≤
      2*(∑ i ∈ s, e i) + killed := by
  have hh : |∑ i ∈ s, ((P i + Q i) - 2*(1/(D*m₀^2)))| ≤ ∑ i ∈ s, 2*e i := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro i hi
    rw [show P i + Q i - 2*(1/(D*m₀^2)) =
        (P i - 1/(D*m₀^2)) + (Q i - 1/(D*m₀^2)) by ring,two_mul]
    exact (abs_add_le _ _).trans (add_le_add (localP i hi) (localQ i hi))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at hh
  rw [show 2*(s.card : ℝ)/(D*m₀^2) = s.card * (2*(1/(D*m₀^2))) by ring]
  rw [abs_le] at hh ⊢
  constructor <;> linarith
def hit (X : ℕ → Ω → V) (l : ℕ) (x : V) (w : Ω) : Prop :=
  ∃ i < l, X i w = x
theorem hit_sum (total : ∑ w, p w = 1) (X : ℕ → Ω → V) (l : ℕ) (x : V) :
    accepted p (clash X l) (hit X l x) =
      ∑ i ∈ range l, accepted p (clash X l) (fun w => X i w = x) := by
  simp_rw [conditional total,div_eq_mul_inv]
  rw [← sum_mul]
  congr 1
  unfold mass
  rw [sum_comm (s := range l)]
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : clash X l w
  · simp [hw]
  by_cases h : hit X l x w
  · obtain ⟨i,hi,e⟩ := h
    have hx : hit X l x w := ⟨i,hi,e⟩
    rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
    · simp [hw,hx,e]
    intro j hj ne
    have hneq : X j w ≠ x := by
      intro g
      rcases lt_or_gt_of_ne ne with lt|gt
      · exact hw ⟨i,hi,j,lt,e.trans g.symm⟩
      exact hw ⟨j,mem_range.mp hj,i,gt,g.trans e.symm⟩
    simp [hneq]
  rw [if_neg (fun t => h t.1),eq_comm]
  exact sum_eq_zero (fun i hi => if_neg (fun a => h ⟨i,mem_range.mp hi,a.1⟩))
theorem one_after_rejection (hp : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (hr : 0 ≤ r) (cap : Cap p X l r) (small : pairs l * r < 1)
    (i : ℕ) (hi : i < l) (x : V) :
    |accepted p (clash X l) (fun w => X i w = x) - mass p (fun w => X i w = x)| ≤
      r * (pairs l * r) / (1 - pairs l * r) := by
  have sub : ({i} : Finset ℕ) ⊆ range l := singleton_subset_iff.mpr (mem_range.mpr hi)
  have eq : fixed X {i} (fun _ => x) = fun w => X i w = x := by
    funext w
    simp [fixed,pin]
  have h := (pins_after_rejection hp total hr cap small _ sub (fun _ => x) (by simp)).2
  rw [eq] at h
  simpa using h
theorem hit_bound (hp : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (hr : 0 ≤ r) (cap : Cap p X l r) (small : pairs l * r < 1)
    (x : V) (a : ℝ) (e : ℕ → ℝ)
    (raw : ∀ i < l, |mass p (fun w => X i w = x) - a| ≤ e i) :
    |accepted p (clash X l) (hit X l x) - l * a| ≤
      l * (r * (pairs l * r) / (1 - pairs l * r)) + ∑ i ∈ range l, e i := by
  let q := r * (pairs l * r) / (1 - pairs l * r)
  have aux :
      |∑ i ∈ range l, (accepted p (clash X l) (fun w => X i w = x) - a)| ≤
        ∑ i ∈ range l, (q + e i) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    exact fun i hi => (abs_sub_le _ _ _).trans
      (add_le_add (one_after_rejection hp total hr cap small i (mem_range.mp hi) x)
        (raw i (mem_range.mp hi)))
  rw [hit_sum total]
  simpa only [q,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_range] using aux
theorem double_hit (hp : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (hr : 0 ≤ r) (cap : Cap p X l r) (small : pairs l * r < 1)
    (x y : V) (xy : x ≠ y) :
    let J := accepted p (clash X l) (fun w => hit X l x w ∧ hit X l y w)
    0 ≤ J ∧ J ≤ (l : ℝ)^2 * r^2 / (1 - pairs l * r) := by
  let B := fun (ij : ℕ × ℕ) w => X ij.1 w = x ∧ X ij.2 w = y
  let S := range l ×ˢ range l
  have bound (z : ℕ × ℕ) (hz : z ∈ S) : mass p (B z) ≤ r^2 := by
    obtain ⟨i,j⟩ := z
    obtain ⟨hi,hj⟩ := mem_product.mp hz
    by_cases ne : i = j
    · subst j
      have no (w : Ω) : ¬ B (i,i) w := fun h => xy (h.1.symm.trans h.2)
      simpa [mass,no] using sq_nonneg r
    let a := fun z => if z = i then x else y
    have sub : ({i,j} : Finset ℕ) ⊆ range l :=
      insert_subset hi (singleton_subset_iff.mpr hj)
    have t := fixed_bound hp total hr cap _ sub a
    have eq : fixed X {i,j} a = B (i,j) := by
      funext w
      simp [fixed,pin,a,B,Ne.symm ne]
    rw [eq] at t
    simpa [ne] using t
  have prob := collision_bound hp total hr cap
  have pos : 0 < 1 - pairs l * r := by linarith
  have pos' : 0 < 1 - mass p (clash X l) := by linarith
  let E := fun w => hit X l x w ∧ hit X l y w
  have h₁ : mass p E ≤ (l : ℝ)^2 * r^2 := by
    refine (cover hp S E B ?_).trans ?_
    · rintro w ⟨⟨i,hi,ex⟩,j,hj,ey⟩
      exact ⟨(i,j),mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩,ex,ey⟩
    simpa only [S,card_product,card_range,nsmul_eq_mul,Nat.cast_mul,sq] using
      sum_le_card_nsmul S (fun z => mass p (B z)) (r^2) bound
  have h₂ := mono hp (E := fun w => E w ∧ clash X l w) (F := E) (fun w h => h.1)
  have h₃ := nonneg hp (fun w => E w ∧ clash X l w)
  change 0 ≤ accepted p _ E ∧ accepted p _ E ≤ _
  unfold accepted
  refine ⟨div_nonneg (sub_nonneg.mpr h₂) pos'.le,?_⟩
  exact (div_le_div_of_nonneg_right ((sub_le_self _ h₃).trans h₁) pos'.le).trans
    (div_le_div_of_nonneg_left (by positivity) pos (by linarith))
theorem cap_of_atoms [Fintype V]
    (bound : ∀ i < l, ∀ E : Ω → Prop, Past X i E → ∀ x : V,
      mass p (fun w => E w ∧ X i w = x) ≤ mass p E * r) : Cap p X l r := by
  classical
  intro i hi E u he hu
  have partition (A : Ω → Prop) :
      (∑ v : V, mass p (fun w => A w ∧ u w = v)) = mass p A := by
    unfold mass
    rw [sum_comm]
    apply sum_congr rfl
    intro w _
    rw [sum_eq_single_of_mem (u w) (mem_univ _)]
    · simp
    exact fun v _ h => if_neg (fun a => h a.2.symm)
  rw [← partition (fun w => E w ∧ X i w = u w),← partition E,sum_mul]
  refine sum_le_sum fun v _ => ?_
  have h : Past X i (fun w => E w ∧ u w = v) := by
    intro w z a
    dsimp only
    rw [he w z a,hu w z a]
  have eq : (fun w => (E w ∧ X i w = u w) ∧ u w = v) =
      (fun w => (E w ∧ u w = v) ∧ X i w = v) := by
    funext w
    by_cases t : u w = v <;> simp [t]
  rw [eq]
  exact bound i hi _ h v
theorem untouched (hp : ∀ w, 0 ≤ p w) (total : ∑ w, p w = 1)
    (hr : 0 ≤ r) (cap : Cap p X l r) (small : pairs l * r < 1)
    (x y : V) (xy : x ≠ y) (m : ℝ) (hm : 0 < m) (e : ℕ → ℝ)
    (rawX : ∀ i < l, |mass p (fun w => X i w = x) - 1/m| ≤ e i)
    (rawY : ∀ i < l, |mass p (fun w => X i w = y) - 1/m| ≤ e i) :
    |accepted p (clash X l) (fun w => ¬ hit X l x w ∧ ¬ hit X l y w) -
      ((m-l)/m)^2| ≤
      2 * (l * (r * (pairs l * r) / (1 - pairs l * r)) + ∑ i ∈ range l, e i) +
        max ((l : ℝ)^2 * r^2 / (1 - pairs l * r)) (((l : ℝ) * (1/m))^2) := by
  have k := double_hit hp total hr cap small x y xy
  have h := local_survival _ _ _ _ _ _ (hit_bound hp total hr cap small x (1/m) e rawX)
    (hit_bound hp total hr cap small y (1/m) e rawY) k.1 k.2
  have hn : 0 < mass p (fun w => ¬ clash X l w) := by
    have t := collision_bound hp total hr cap
    have h1 : mass p (fun _ => True) = 1 := by simp [mass,total]
    have q := split_mass p (clash X l) (fun _ => True)
    simp only [true_and,h1] at q
    linarith
  let A := hit X l x
  let B := hit X l y
  let C := fun w => ¬ clash X l w
  have q : mass p (fun w => (¬ A w ∧ ¬ B w) ∧ C w) =
      mass p C - mass p (fun w => A w ∧ C w) - mass p (fun w => B w ∧ C w) +
        mass p (fun w => (A w ∧ B w) ∧ C w) := by
    unfold mass
    rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    by_cases a : A w <;> by_cases b : B w <;> by_cases c : C w <;> simp [a,b,c]
  have idn : accepted p (clash X l) (fun w => ¬ A w ∧ ¬ B w) =
      1 - accepted p (clash X l) A - accepted p (clash X l) B +
        accepted p (clash X l) (fun w => A w ∧ B w) := by
    simp_rw [conditional total]
    unfold C at q
    rw [q,add_div,sub_div,sub_div,div_self hn.ne']
  rw [idn,show (m-l)/m = 1 - (l : ℝ) * (1/m) by field_simp]
  exact h
end StarEdge
namespace StarWalk
open Finset
open scoped Classical
noncomputable section
structure Law (S : Type) [Fintype S] where
  p : S → ℝ
  pos : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1
variable {S V : Type} [Fintype S] [Fintype V]
def mean (p : Law S) (g : S → ℝ) := ∑ x, p.p x * g x
def pureLaw (x : S) : Law S where
  p y := if x = y then 1 else 0
  pos y := by split <;> simp
  total := by simp
theorem mean_pure (x : S) (g : S → ℝ) : mean (pureLaw x) g = g x := by
  simp [mean,pureLaw,ite_mul]
def uniform (s : Finset V) (h : s.Nonempty) : Law V where
  p v := if v ∈ s then 1 / (s.card : ℝ) else 0
  pos v := by split <;> positivity
  total := by
    have t : (s.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
    rw [← sum_filter,show (univ.filter fun v => v ∈ s) = s by ext; simp,
      sum_const,nsmul_eq_mul]
    field_simp
theorem mean_const (q : Law V) (b : ℝ) : mean q (fun _ => b) = b := by
  unfold mean
  rw [← sum_mul,q.total,one_mul]
def advance (p : Law S) (K : S → Law V) (U : S → V → S) : Law S where
  p y := ∑ x, p.p x * ∑ v, (K x).p v * (if U x v = y then 1 else 0)
  pos y := by
    refine sum_nonneg fun x _ => mul_nonneg (p.pos x)
      (sum_nonneg fun v _ => mul_nonneg ((K x).pos v) ?_)
    split <;> simp
  total := by
    rw [sum_comm]
    conv_rhs => rw [← p.total]
    apply sum_congr rfl
    intro x _
    rw [← mul_sum,sum_comm]
    simp only [mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,if_true,(K x).total]
theorem transition (p : Law S) (K : S → Law V) (U : S → V → S) (g : S → ℝ) :
    mean (advance p K U) g = mean p (fun x => mean (K x) (fun v => g (U x v))) := by
  unfold mean
  simp only [advance,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [mul_assoc,← mul_sum]
  congr 1
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [ite_mul,one_mul,zero_mul,mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true]
def run (p : Law S) (K : ℕ → S → Law V) (U : ℕ → S → V → S) : ℕ → Law S
  | 0 => p
  | n+1 => advance (run p K U n) (K n) (U n)
theorem evolve (p : Law S) (K : ℕ → S → Law V) (U : ℕ → S → V → S)
    (n : ℕ) (g : S → ℝ) :
    mean (run p K U (n+1)) g =
    mean (run p K U n) (fun x => mean (K n x) (fun v => g (U n x v))) :=
  transition _ _ _ _
theorem mass_mean (p : Law S) (E : S → Prop) :
    StarEdge.mass p.p E = mean p (fun x => if E x then 1 else 0) := by
  simp [StarEdge.mass,mean,mul_ite]
variable {L : ℕ}
abbrev Tape (L : ℕ) (V : Type) := Fin L → V
def read (v₀ : V) (i : ℕ) (x : Tape L V) : V :=
  if h : i < L then x ⟨i,h⟩ else v₀
def write (i : ℕ) (x : Tape L V) (v : V) : Tape L V :=
  fun j => if j.val = i then v else x j
omit [Fintype V] in
theorem same (v₀ : V) (i : ℕ) (hi : i < L) (x : Tape L V) (v : V) :
    read v₀ i (write i x v) = v := by simp [read,write,hi]
omit [Fintype V] in
theorem before (v₀ : V) (i j : ℕ) (hj : j < i) (x : Tape L V) (v : V) :
    read v₀ j (write i x v) = read v₀ j x := by
  simp [read,write,hj.ne]
def paths (v₀ : V) (K : ℕ → Tape L V → Law V) :=
  run (pureLaw (fun _ => v₀)) K write
theorem stable (v₀ : V) (K : ℕ → Tape L V → Law V) (i n : ℕ)
    (g : Tape L V → ℝ) (hg : StarEdge.Past (read v₀) i g) (hn : i ≤ n) :
    mean (paths v₀ K n) g = mean (paths v₀ K i) g := by
  induction n,hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [← ih]
    unfold paths
    rw [evolve]
    refine sum_congr rfl fun x _ => ?_
    have e : (fun v => g (write n x v)) = fun _ : V => g x := by
      funext v
      exact hg _ _ (fun j hj => before v₀ n j (hj.trans_le hn) x v)
    dsimp only
    rw [e,mean_const]
theorem event_stable (v₀ : V) (K : ℕ → Tape L V → Law V) (i n : ℕ)
    (E : Tape L V → Prop) (he : StarEdge.Past (read v₀) i E) (hn : i ≤ n) :
    StarEdge.mass (paths v₀ K n).p E = StarEdge.mass (paths v₀ K i).p E := by
  rw [mass_mean,mass_mean]
  apply stable _ _ _ _ _ _ hn
  intro x y h
  dsimp only
  rw [he _ _ h]
theorem reveal (v₀ : V) (K : ℕ → Tape L V → Law V) (i : ℕ) (hi : i < L)
    (E : Tape L V → Prop) (he : StarEdge.Past (read v₀) i E) (a : V) :
    StarEdge.mass (paths v₀ K L).p (fun x => E x ∧ read v₀ i x = a) =
      ∑ x, if E x then (paths v₀ K i).p x * (K i x).p a else 0 := by
  have vis : StarEdge.Past (read v₀) (i+1)
      (fun x : Tape L V => E x ∧ read v₀ i x = a) := by
    intro x y h
    dsimp only
    rw [he x y (fun j hj => h j (by omega)),h i (by omega)]
  rw [event_stable _ _ _ _ _ vis hi,mass_mean]
  unfold paths
  rw [evolve]
  refine sum_congr rfl fun x _ => ?_
  have pre (v : V) : E (write i x v) = E x :=
    he _ _ (fun j hj => before v₀ i j hj x v)
  by_cases b : E x <;> simp [mean,pre,same v₀ i hi,b,mul_ite]
theorem cap (v₀ : V) (K : ℕ → Tape L V → Law V) (r : ℝ)
    (bound : ∀ i < L, ∀ x v, (K i x).p v ≤ r) :
    StarEdge.Cap (paths v₀ K L).p (read v₀) L r := by
  apply StarEdge.cap_of_atoms
  intro i hi E he a
  rw [reveal _ _ i hi E he,event_stable _ _ _ _ _ he hi.le]
  unfold StarEdge.mass
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  by_cases b : E x
  · simp only [if_pos b]
    exact mul_le_mul_of_nonneg_left (bound i hi x a) ((paths v₀ K i).pos x)
  simp [b]
def kernel (v₀ : V) (parent : ℕ → ℕ) (ρ : Law V) (P : V → Law V)
    (i : ℕ) (x : Tape L V) : Law V :=
  if i = 0 then ρ else P (read v₀ (parent i) x)
theorem joint (v₀ : V) (parent : ℕ → ℕ) (ρ : Law V) (P : V → Law V)
    (i : ℕ) (hi : i < L) (h : parent i < i) (a b : V) :
    let p := paths v₀ (kernel (L := L) v₀ parent ρ P) L
    StarEdge.mass p.p (fun x => read v₀ (parent i) x = a ∧ read v₀ i x = b) =
      StarEdge.mass p.p (fun x => read v₀ (parent i) x = a) * (P a).p b := by
  have he : StarEdge.Past (read v₀) i (fun x : Tape L V => read v₀ (parent i) x = a) :=
    fun x y e => by dsimp; rw [e _ h]
  dsimp only
  rw [reveal _ _ _ hi _ he,event_stable _ _ _ _ _ he hi.le]
  unfold StarEdge.mass
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  by_cases e : read v₀ (parent i) x = a <;> simp [kernel,show i ≠ 0 by omega,e]
def walk (N : V → Finset V) (hn : ∀ x, (N x).Nonempty) (x : V) := uniform (N x) (hn x)
theorem tree_cap (v₀ : V) (parent : ℕ → ℕ) (ρ : Law V)
    (N : V → Finset V) (hn : ∀ x, (N x).Nonempty) (r : ℝ)
    (root : ∀ v, ρ.p v ≤ r) (deg : ∀ x, 1 / ((N x).card : ℝ) ≤ r) :
    StarEdge.Cap (paths v₀ (kernel (L := L) v₀ parent ρ (walk N hn)) L).p (read v₀) L r := by
  apply cap
  intro i _ x v
  by_cases e : i = 0
  · simpa [kernel,e] using root v
  simp only [kernel,if_neg e,walk,uniform]
  split
  · exact deg _
  exact (ρ.pos v).trans (root v)
def vol (N : V → Finset V) : ℝ := ∑ x, ((N x).card : ℝ)
def degreeLaw (N : V → Finset V) (ha : 0 < vol N) : Law V where
  p x := (N x).card / vol N
  pos x := by positivity
  total := by simp only [div_eq_mul_inv,← sum_mul]; exact mul_inv_cancel₀ ha.ne'
def reject (p : Law S) (F : S → Prop) (h : 0 < StarEdge.mass p.p (fun s => ¬F s)) :
    Law S where
  p s := (if ¬F s then p.p s else 0) / StarEdge.mass p.p (fun x => ¬F x)
  pos s := div_nonneg (by split <;> simp [p.pos]) h.le
  total := by
    simp only [div_eq_mul_inv,← sum_mul]
    refine Eq.trans ?_ (mul_inv_cancel₀ h.ne')
    congr 1
    refine sum_congr rfl fun s _ => ?_
    by_cases e : F s <;> simp [e]
theorem accepted_law (p : Law S) (F : S → Prop) (h : 0 < StarEdge.mass p.p (fun s => ¬F s))
    (E : S → Prop) :
    StarEdge.mass (reject p F h).p E = StarEdge.accepted p.p F E := by
  rw [StarEdge.conditional p.total]
  unfold StarEdge.mass
  rw [div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun s _ => ?_
  by_cases e : E s <;> simp [e,reject,StarEdge.mass,div_eq_mul_inv]
theorem feasible (p : Law (Tape L V)) (v₀ : V) (r : ℝ) (hr : 0 ≤ r)
    (hc : StarEdge.Cap p.p (read v₀) L r) (hs : StarEdge.pairs L * r < 1) :
    0 < StarEdge.mass p.p (fun x => ¬StarEdge.clash (read v₀) L x) := by
  have h := (StarEdge.collision_bound p.pos p.total hr hc).trans_lt hs
  have s := StarEdge.split_mass p.p (StarEdge.clash (read v₀) L) (fun _ => True)
  simp only [true_and,show StarEdge.mass p.p (fun _ => True) = 1 by
    simp [StarEdge.mass,p.total]] at s
  linarith
def marginal (v₀ : V) (p : Law (Tape L V)) (i : ℕ) : Law V where
  p a := StarEdge.mass p.p (fun x => read v₀ i x = a)
  pos a := StarEdge.nonneg p.pos _
  total := by
    unfold StarEdge.mass
    rw [sum_comm]
    simp [p.total]
theorem propagation (v₀ : V) (parent : ℕ → ℕ) (ρ : Law V) (P : V → Law V)
    (i : ℕ) (hi : i < L) (h : parent i < i) (y : V) :
    let p := paths v₀ (kernel (L := L) v₀ parent ρ P) L
    (marginal v₀ p i).p y = mean (marginal v₀ p (parent i)) (fun x => (P x).p y) := by
  simp only [mean,marginal,← joint v₀ parent ρ P i hi h]
  unfold StarEdge.mass
  rw [sum_comm (s := univ (α := V))]
  refine sum_congr rfl fun x _ => ?_
  by_cases e : read v₀ i x = y <;> simp [e]
theorem root (v₀ : V) (parent : ℕ → ℕ) (ρ : Law V) (P : V → Law V)
    (hl : 0 < L) (y : V) :
    let p := paths v₀ (kernel (L := L) v₀ parent ρ P) L
    (marginal v₀ p 0).p y = ρ.p y := by
  have he : StarEdge.Past (read v₀) 0 (fun _ : Tape L V => True) := fun _ _ _ => rfl
  have h := reveal v₀ (kernel v₀ parent ρ P) 0 hl _ he y
  simpa only [true_and,if_true,kernel,← sum_mul,Law.total,one_mul,marginal] using h
theorem column (p π : Law V) (q : V → ℝ) (b δ R : ℝ)
    (stat : mean π q = b) (minor : ∀ x, δ*b ≤ q x)
    (near : ∀ x, |p.p x - π.p x| ≤ R * π.p x) :
    |mean p q - b| ≤ ((1-δ)*R)*b := by
  have s : ∑ x, π.p x * (q x-δ*b) = b-δ*b := by
    unfold mean at stat
    simp only [mul_sub,sum_sub_distrib,← sum_mul,stat,π.total,one_mul]
  have e : ∑ x, (p.p x - π.p x)*(q x-δ*b) = mean p q-b := by
    simp only [sub_mul,sum_sub_distrib,s]
    simp only [mean,mul_sub,sum_sub_distrib,← sum_mul,p.total,one_mul]
    ring
  rw [← e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x, R*(π.p x*(q x-δ*b)) := by
      refine sum_le_sum fun x _ => ?_
      have h := sub_nonneg.mpr (minor x)
      rw [abs_mul,abs_of_nonneg h,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (near x) h
    _ = _ := by rw [← mul_sum,s]; ring
def two (P : V → Law V) (x y : V) := mean (P x) (fun z => (P z).p y)
theorem twice (p : Law V) (P : V → Law V) (y : V) :
    mean p (fun x => two P x y) =
      ∑ z, mean p (fun x => (P x).p z) * (P z).p y := by
  simp only [mean,two,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]
theorem grandchild (v₀ : V) (parent : ℕ → ℕ) (ρ π : Law V) (P : V → Law V)
    (i : ℕ) (hi : i < L) (h : parent i < i) (g : parent (parent i) < parent i)
    (k : ℕ) (a δ R : ℝ) (ha : 0 ≤ a)
    (common : ∀ x y, ∃ B : Finset V, k ≤ B.card ∧ ∀ z ∈ B, a ≤ (P x).p z ∧ a ≤ (P z).p y)
    (stat : ∀ y, mean π (fun x => (P x).p y) = π.p y)
    (minor : ∀ y, δ * π.p y ≤ k*(a*a)) :
    let p := paths v₀ (kernel (L := L) v₀ parent ρ P) L
    (∀ x, |(marginal v₀ p (parent (parent i))).p x - π.p x| ≤ R * π.p x) →
    ∀ y, |(marginal v₀ p i).p y - π.p y| ≤ ((1-δ)*R)*π.p y := by
  intro p near y
  have s : mean π (fun x => two P x y) = π.p y := by
    rw [twice]
    simp only [stat]
    exact stat y
  have u (x : V) : δ * π.p y ≤ two P x y :=
    (minor y).trans (StarMix.twoStep (fun x z => (P x).p z) a k ha
      (fun x => (P x).pos) common x y)
  have c := column _ _ _ _ _ _ s u near
  rw [twice] at c
  have d (z : V) : (marginal v₀ p (parent i)).p z = mean (marginal v₀ p (parent (parent i))) (fun x => (P x).p z) :=
    propagation v₀ parent ρ P (parent i) (h.trans hi) g z
  simp_rw [← d] at c
  have dy : (marginal v₀ p i).p y = mean (marginal v₀ p (parent i)) (fun x => (P x).p y) :=
    propagation v₀ parent ρ P i hi h y
  rw [dy]
  exact c
end
end StarWalk
namespace StarStop
open StarWalk Finset Real
open scoped Classical
noncomputable section
variable {S V I : Type} [Fintype S] [Fintype V]
theorem chord (x t c : ℝ) (hc : 0 < c) (hx : |x| ≤ c) :
    exp (t*x) ≤ cosh (t*c) + x * ((exp (t*c)-exp (-(t*c)))/(2*c)) := by
  obtain ⟨l,u⟩ := abs_le.mp hx
  let a := (c+x)/(2*c)
  let b := (c-x)/(2*c)
  have ha : 0 ≤ a := div_nonneg (by linarith) (by positivity)
  have hb : 0 ≤ b := div_nonneg (by linarith) (by positivity)
  have hab : a+b = 1 := by unfold a b; field_simp; ring
  have h := convexOn_exp.2 (Set.mem_univ (t*c)) (Set.mem_univ (-(t*c))) ha hb hab
  simp only [smul_eq_mul] at h
  have eq : a*(t*c)+b*(-(t*c)) = t*x := by unfold a b; field_simp; ring
  rw [eq] at h
  apply h.trans
  rw [cosh_eq]
  unfold a b
  apply le_of_eq
  field_simp
  ring
theorem hoeffding (q : Law V) (X : V → ℝ) (t c : ℝ) (hc : 0 < c)
    (center : mean q X = 0) (bounded : ∀ v, 0 < q.p v → |X v| ≤ c) :
    mean q (fun v => exp (t*X v)) ≤ exp ((t*c)^2/2) := by
  let k := (exp (t*c)-exp (-(t*c)))/(2*c)
  have h : mean q (fun v => exp (t*X v)) ≤
      mean q (fun v => cosh (t*c)+X v*k) := by
    refine sum_le_sum fun v _ => ?_
    rcases (q.pos v).eq_or_lt with e|lt
    · rw [← e,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (chord _ _ _ hc (bounded v lt)) lt.le
  apply h.trans
  unfold mean at center ⊢
  simp only [mul_add,sum_add_distrib,← mul_assoc,← sum_mul,q.total,center,one_mul,zero_mul,add_zero]
  exact cosh_le_exp_half_sq _
def bad (Y : I → S → ℝ) (R : S → ℝ) (s : S) : Prop :=
  ∃ i, R s ≤ |Y i s|
def stop (Y : I → S → ℝ) (R : S → ℝ) (U : ℕ → S → V → S)
    (j : ℕ) (s : S) (v : V) := if bad Y R s then s else U j s v
def change (U : ℕ → S → V → S) (g : S → ℝ) (j : ℕ) (s : S) (v : V) :=
  g (U j s v) - g s
structure Control (K : ℕ → S → Law V) (U : ℕ → S → V → S)
    (Y : I → S → ℝ) (R : S → ℝ) (c : ℝ) (n : ℕ) : Prop where
  drift : ∀ j < n, ∀ s, ¬bad Y R s → ∀ i v, 0 < (K j s).p v →
    |mean (K j s) (change U (Y i) j s)| ≤ R (U j s v) - R s
  noise : ∀ j < n, ∀ s, ¬bad Y R s → ∀ i v, 0 < (K j s).p v →
    |change U (Y i) j s v - mean (K j s) (change U (Y i) j s)| ≤ c
omit [Fintype S] in
theorem step_mgf (K : ℕ → S → Law V) (U : ℕ → S → V → S)
    (Y : I → S → ℝ) (R : S → ℝ) (c t : ℝ) (n : ℕ)
    (hc : 0 < c) (ctl : Control K U Y R c n) (i : I) (j : ℕ) (hj : j < n) (s : S) :
    let f := fun x => exp (t*Y i x - |t| * R x)
    mean (K j s) (fun v => f (stop Y R U j s v)) ≤ f s * exp ((t*c)^2/2) := by
  intro f
  by_cases h : bad Y R s
  · have e : (fun v => f (stop Y R U j s v)) = fun _ : V => f s := by
      funext v; simp [stop,h]
    rw [e,mean_const]
    apply le_mul_of_one_le_right (exp_pos _).le
    exact Real.one_le_exp_iff.mpr (by positivity)
  let X := change U (Y i) j s
  let m := mean (K j s) X
  let Z := fun v => X v - m
  have cen : mean (K j s) Z = 0 := by
    simp only [mean,Z,mul_sub,sum_sub_distrib,← sum_mul,(K j s).total,one_mul]
    exact sub_self _
  have mg := hoeffding (K j s) Z t c hc cen (ctl.noise j hj s h i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left mg (show 0 ≤ f s from (exp_pos _).le))
  unfold mean
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  rcases ((K j s).pos v).eq_or_lt with e|lt
  · simp only [← e,zero_mul,mul_zero,le_refl]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ lt.le
  have b : t*m ≤ |t| * (R (U j s v) - R s) :=
    (le_abs_self (t*m)).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (ctl.drift j hj s h i v lt) (abs_nonneg t))
  simp only [f,stop,if_neg h,← exp_add,Real.exp_le_exp,Z,X,change]
  linarith
theorem mgf (K : ℕ → S → Law V) (U : ℕ → S → V → S)
    (Y : I → S → ℝ) (R : S → ℝ) (c t : ℝ) (n : ℕ)
    (hc : 0 < c) (ctl : Control K U Y R c n) (i : I) (s₀ : S) (j : ℕ) (hj : j ≤ n) :
    mean (run (pureLaw s₀) K (stop Y R U) j) (fun x => exp (t*Y i x - |t| * R x)) ≤
      exp (t*Y i s₀ - |t| * R s₀ + j*((t*c)^2/2)) := by
  induction j with
  | zero => simp [run,mean_pure]
  | succ j ih =>
    have old := ih (by omega)
    rw [evolve,Nat.cast_succ,add_mul,one_mul,← add_assoc,exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right old (exp_pos _).le)
    unfold mean
    rw [sum_mul]
    refine sum_le_sum fun s _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (step_mgf K U Y R c t n hc ctl i j hj s)
      ((run (pureLaw s₀) K (stop Y R U) j).pos s)
variable [Fintype I] (K : ℕ → S → Law V) (U : ℕ → S → V → S)
    (Y : I → S → ℝ) (R : S → ℝ) (s₀ : S)
def stopped (j : ℕ) := run (pureLaw s₀) K (stop Y R U) j
omit [Fintype I] in
theorem two_sides (p : Law S) (i : I) (t : ℝ) (ht : 0 ≤ t) :
    StarEdge.mass p.p (fun s => R s ≤ |Y i s|) ≤
    mean p (fun s => exp (t*Y i s - |t| * R s)) +
    mean p (fun s => exp (-t*Y i s - |-t| * R s)) := by
  unfold StarEdge.mass mean
  rw [← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  simp only [abs_neg,abs_of_nonneg ht,← mul_add]
  split
  next h =>
    apply le_mul_of_one_le_right (p.pos s)
    rcases le_abs.mp h with e|e
    · exact (Real.one_le_exp_iff.mpr (sub_nonneg.mpr
        (mul_le_mul_of_nonneg_left e ht))).trans (le_add_of_nonneg_right (exp_pos _).le)
    apply le_add_of_nonneg_of_le (exp_pos _).le
    rw [Real.one_le_exp_iff]
    nlinarith
  exact mul_nonneg (p.pos s) (by positivity)
theorem azuma (c u t : ℝ) (n : ℕ) (hc : 0 < c) (ht : 0 ≤ t)
    (ctl : Control K U Y R c n) (start : ∀ i, |Y i s₀| + u ≤ R s₀) :
    StarEdge.mass (stopped K U Y R s₀ n).p (bad Y R) ≤
    Fintype.card I * (2 * exp (-t*u + n*((t*c)^2/2))) := by
  let p := stopped K U Y R s₀ n
  refine (StarEdge.cover p.pos univ (bad Y R) (fun i s => R s ≤ |Y i s|)
    (fun s ⟨i,hi⟩ => ⟨i,mem_univ _,hi⟩)).trans ?_
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i _ => (two_sides Y R p i t ht).trans ?_
  rw [two_mul]
  refine add_le_add ((mgf K U Y R c t n hc ctl i s₀ n le_rfl).trans ?_)
    ((mgf K U Y R c (-t) n hc ctl i s₀ n le_rfl).trans ?_)
  · rw [Real.exp_le_exp,abs_of_nonneg ht]
    have h := mul_le_mul_of_nonneg_left
      ((add_le_add_left (le_abs_self (Y i s₀)) u).trans (start i)) ht
    linarith
  rw [Real.exp_le_exp,abs_neg,abs_of_nonneg ht,neg_mul,neg_mul t c,neg_sq]
  have h := mul_le_mul_of_nonneg_left
    ((add_le_add_left (neg_le_abs (Y i s₀)) u).trans (start i)) ht
  linarith
def incoming (j : ℕ) :=
  mean (stopped K U Y R s₀ j) fun s =>
    if bad Y R s then 0 else mean (K j s) (fun v => if bad Y R (U j s v) then 1 else 0)
omit [Fintype I] in
theorem first_exit (n : ℕ) :
    StarEdge.mass (stopped K U Y R s₀ n).p (bad Y R) =
    (if bad Y R s₀ then 1 else 0) + ∑ j ∈ range n, incoming K U Y R s₀ j := by
  induction n with
  | zero => simp [mass_mean,stopped,run,mean_pure]
  | succ n ih =>
    rw [sum_range_succ,← add_assoc,← ih,mass_mean,mass_mean]
    unfold incoming stopped
    rw [evolve]
    unfold mean
    rw [← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    by_cases b : bad Y R s <;> simp [stop,b,(K n s).total]
theorem stopped_bound (c u : ℝ) (n : ℕ) (hc : 0 < c) (hu : 0 < u) (hn : 0 < n)
    (ctl : Control K U Y R c n) (start : ∀ i, |Y i s₀| + u ≤ R s₀) :
    ∑ j ∈ range n, incoming K U Y R s₀ j ≤
      Fintype.card I * (2 * exp (-(u^2)/(2*n*c^2))) := by
  have safe : ¬bad Y R s₀ := fun ⟨i,hi⟩ => by linarith [start i]
  have h := azuma K U Y R s₀ c u (u/(n*c^2)) n hc (by positivity) ctl start
  rw [first_exit,if_neg safe,zero_add] at h
  have hn' : 0 < (n : ℝ) := by positivity
  have e : -(u/(n*c^2))*u + n*((u/(n*c^2)*c)^2/2) = -(u^2)/(2*n*c^2) := by
    field_simp
    ring
  rwa [e] at h
omit [Fintype I] [Fintype S] in
theorem normalized (q : Law V) (X D : V → ℝ) (m l f e : ℝ)
    (hm : l < m) (_hl : 0 ≤ l)
    (eq : ∀ v, 0 < q.p v → X v = (m*f-D v)/(m-l)-f)
    (bounds : ∀ v, 0 < q.p v → 0 ≤ D v ∧ D v ≤ l)
    (dr : |mean q D - l*f| ≤ e) :
    |mean q X| ≤ e/(m-l) ∧ ∀ v, 0 < q.p v → |X v - mean q X| ≤ l/(m-l) := by
  have hd := sub_pos.mpr hm
  have eX (v : V) (h : 0 < q.p v) : X v = (l*f-D v)/(m-l) := by
    rw [eq v h]; field_simp; ring
  have avg : mean q X = (l*f-mean q D)/(m-l) := by
    have a : mean q X = mean q (fun v => (l*f-D v)/(m-l)) := by
      refine sum_congr rfl fun v _ => ?_
      rcases (q.pos v).eq_or_lt with h|h
      · simp [← h]
      rw [eX v h]
    rw [a]
    simp only [mean,div_eq_mul_inv,← mul_assoc,← sum_mul,mul_sub,sum_sub_distrib,q.total,one_mul]
  rw [avg]
  constructor
  · rw [abs_div,abs_of_pos hd,abs_sub_comm]
    exact div_le_div_of_nonneg_right dr hd.le
  intro v hv
  have low : 0 ≤ mean q D := by
    refine sum_nonneg fun w _ => ?_
    rcases (q.pos w).eq_or_lt with h|h
    · simp [← h]
    exact mul_nonneg h.le (bounds w h).1
  have high : mean q D ≤ l := by
    conv_rhs => rw [← mean_const q l]
    refine sum_le_sum fun w _ => ?_
    rcases (q.pos w).eq_or_lt with h|h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left (bounds w h).2 h.le
  rw [eX v hv,← sub_div,abs_div,abs_of_pos hd]
  apply div_le_div_of_nonneg_right _ hd.le
  obtain ⟨a,b⟩ := bounds v hv
  rw [abs_le]
  constructor <;> linarith
def removed (X : ℕ → S → V) (l : ℕ) (A : Finset V) (s : S) : ℝ :=
  ∑ x ∈ A, if StarEdge.hit X l x s then (1 : ℝ) else 0
omit [Fintype V] [Fintype I] in
theorem test_drift (p : Law S) (X : ℕ → S → V) (l : ℕ) (A : Finset V)
    (r a : ℝ) (e : ℕ → ℝ) (hr : 0 ≤ r)
    (cap : StarEdge.Cap p.p X l r) (small : StarEdge.pairs l * r < 1)
    (ok : 0 < StarEdge.mass p.p (fun s => ¬StarEdge.clash X l s))
    (raw : ∀ x ∈ A, ∀ i < l, |StarEdge.mass p.p (fun w => X i w = x) - a| ≤ e i) :
    |mean (reject p (StarEdge.clash X l) ok) (removed X l A) - l*(A.card*a)| ≤
    A.card * (l * (r * (StarEdge.pairs l * r) / (1 - StarEdge.pairs l * r)) +
      ∑ i ∈ range l, e i) := by
  let q := reject p (StarEdge.clash X l) ok
  have eq : mean q (removed X l A) =
      ∑ x ∈ A, StarEdge.accepted p.p (StarEdge.clash X l) (StarEdge.hit X l x) := by
    simp only [mean,removed,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← accepted_law p _ ok,mass_mean]
    rfl
  rw [eq,mul_left_comm (l : ℝ),← nsmul_eq_mul,← sum_const,← sum_sub_distrib,
    ← nsmul_eq_mul A.card,← sum_const]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx =>
    StarEdge.hit_bound p.pos p.total hr cap small x a e (raw x hx))
omit [Fintype V] [Fintype I] [Fintype S] in
theorem removed_range (X : ℕ → S → V) (l : ℕ) (A : Finset V) (s : S) :
    0 ≤ removed X l A s ∧ removed X l A s ≤ l := by
  have sub : A.filter (fun x => StarEdge.hit X l x s) ⊆ (range l).image (fun j => X j s) := by
    intro x hx
    obtain ⟨i,hi,e⟩ := (mem_filter.mp hx).2
    exact mem_image.mpr ⟨i,mem_range.mpr hi,e⟩
  have h := (card_le_card sub).trans card_image_le
  rw [card_range] at h
  unfold removed
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact ⟨by positivity,by exact_mod_cast h⟩
def safeTrace : ℕ → S → Prop
  | 0, s => s = s₀ ∧ ¬bad Y R s
  | j+1, s => ¬bad Y R s ∧ ∃ x v, safeTrace j x ∧ 0 < (K j x).p v ∧ U j x v = s
omit [Fintype I] [Fintype S] [Fintype V] in
theorem positive_term {T : Type} [Fintype T] (f : T → ℝ) (h : 0 < ∑ x, f x) :
    ∃ x, 0 < f x := by
  by_contra! e
  exact (not_lt.mpr (sum_nonpos fun x _ => e x)) h
omit [Fintype I] in
theorem recover (n : ℕ) (s : S) (good : ¬bad Y R s)
    (pos : 0 < (stopped K U Y R s₀ n).p s) : safeTrace K U Y R s₀ n s := by
  induction n generalizing s with
  | zero =>
    simp [stopped,run,pureLaw] at pos
    by_cases e : s₀ = s
    · exact ⟨e.symm,good⟩
    simp [e] at pos
  | succ j ih =>
    let q := stopped K U Y R s₀ j
    change 0 < ∑ x, q.p x * ∑ v, (K j x).p v *
      (if stop Y R U j x v = s then 1 else 0) at pos
    obtain ⟨x,hx⟩ := positive_term _ pos
    have px : 0 < q.p x := (q.pos x).lt_of_ne fun e => by rw [← e,zero_mul] at hx; exact lt_irrefl _ hx
    obtain ⟨v,hv⟩ := positive_term _ (pos_of_mul_pos_right hx px.le)
    by_cases eq : stop Y R U j x v = s
    · have gx : ¬bad Y R x := by
        intro b
        simp [stop,b] at eq
        exact good (eq ▸ b)
      simp only [if_pos eq,mul_one] at hv
      exact ⟨good,x,v,ih _ gx px,hv,by simpa [stop,gx] using eq⟩
    simp [eq] at hv
end
end StarStop
namespace StarCut
open Finset
open scoped Classical
variable (p : ℕ → ℕ)
inductive Below : ℕ → ℕ → Prop
| self (i : ℕ) : Below i i
| down {i j : ℕ} (lt : p j < j) (h : Below i (p j)) : Below i j
variable {p}
theorem prior {x y : ℕ} (h : Below p x y) : x ≤ y := by
  induction h with
  | self => exact le_rfl
  | down lt _ ih => exact ih.trans lt.le
def Closed (p : ℕ → ℕ) (S : Finset ℕ) :=
  0 ∈ S ∧ ∀ x ∈ S, x ≠ 0 → p x ∈ S ∧ p x < x
noncomputable def cone (p : ℕ → ℕ) (S : Finset ℕ) (x : ℕ) :=
  S.filter (Below p x)
noncomputable def children (p : ℕ → ℕ) (S : Finset ℕ) (x : ℕ) :=
  S.filter (fun y => p y = x ∧ x < y)
theorem first {S : Finset ℕ} (cl : Closed p S) {x y : ℕ}
    (h : Below p x y) (hy : y ∈ S) :
    y = x ∨ ∃ z ∈ children p S x, Below p z y := by
  induction h with
  | self => exact Or.inl rfl
  | @down j lt _ ih =>
    right
    rcases ih (cl.2 j hy (by omega)).1 with e|⟨z,hz,b⟩
    · exact ⟨j,mem_filter.mpr ⟨hy,e,by omega⟩,.self _⟩
    exact ⟨z,hz,.down lt b⟩
theorem allRoot {S : Finset ℕ} (cl : Closed p S) (y : ℕ) (hy : y ∈ S) :
    Below p 0 y := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_cases b : y = 0
    · subst y; exact .self _
    obtain ⟨u,t⟩ := cl.2 y hy b
    exact .down t (ih _ t u)
theorem bound {S : Finset ℕ} (cl : Closed p S) {x d K : ℕ}
    (deg : (children p S x).card ≤ d)
    (light : ∀ z ∈ children p S x, (cone p S z).card < K) :
    (cone p S x).card ≤ 1+d*K := by
  have sub : cone p S x ⊆ insert x ((children p S x).biUnion (cone p S)) := by
    intro y hy
    obtain ⟨a,b⟩ := mem_filter.mp hy
    rcases first cl b a with e|⟨z,hz,h⟩
    · exact mem_insert.mpr (Or.inl e)
    exact mem_insert.mpr (Or.inr (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨a,h⟩⟩))
  have s := sum_le_sum (s := children p S x) fun z hz => (light z hz).le
  rw [sum_const,smul_eq_mul] at s
  have b := (card_biUnion_le.trans s).trans (Nat.mul_le_mul_right K deg)
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by omega))
inductive Schedule (p : ℕ → ℕ) (d K : ℕ) : Finset ℕ → ℕ → Prop
| start {S} (cl : Closed p S) (small : S.card ≤ 1+d*K) : Schedule p d K S 0
| push {S B q x} (prev : Schedule p d K S q)
    (dis : Disjoint S B) (lo : K ≤ B.card) (hi : B.card ≤ 1+d*K)
    (r : x ∈ B) (out : p x ∈ S) (lt : p x < x)
    (inside : ∀ y ∈ B, y ≠ x → p y ∈ B ∧ p y < y) :
    Schedule p d K (S ∪ B) (q+1)
theorem splitTree (S : Finset ℕ) (cl : Closed p S) (d K : ℕ)
    (deg : ∀ i, (children p S i).card ≤ d) :
    ∃ q, Schedule p d K S q ∧ q*K < S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let H := S.filter fun i => 0 < i ∧ K ≤ (cone p S i).card
    by_cases ex : H.Nonempty
    · let x := H.max' ex
      obtain ⟨hx,nz,big⟩ := mem_filter.mp (show x ∈ H from max'_mem _ _)
      let B := cone p S x
      have root : x ∈ B := mem_filter.mpr ⟨hx,.self _⟩
      have sub : B ⊆ S := filter_subset _ _
      have light : ∀ z ∈ children p S x, (cone p S z).card < K := by
        intro z hz
        obtain ⟨u,_,l⟩ := mem_filter.mp hz
        by_contra! h
        exact (not_le.mpr l) (le_max' H z (mem_filter.mpr ⟨u,by omega,h⟩))
      have small := bound cl (deg x) light
      have rest : Closed p (S \ B) := by
        constructor
        · exact mem_sdiff.mpr ⟨cl.1,fun h => (not_le.mpr nz) (prior (mem_filter.mp h).2)⟩
        intro y hy y0
        obtain ⟨s,n⟩ := mem_sdiff.mp hy
        obtain ⟨a,b⟩ := cl.2 y s y0
        exact ⟨mem_sdiff.mpr ⟨a,fun h => n (mem_filter.mpr
          ⟨s,.down b (mem_filter.mp h).2⟩)⟩,b⟩
      obtain ⟨q,sched,nb⟩ := ih (S \ B)
        ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hx)).2 root⟩ rest (fun i =>
          (card_le_card (show children p (S \ B) i ⊆ children p S i from
            fun _ h => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp h).1).1,
              (mem_filter.mp h).2⟩)).trans (deg i))
      obtain ⟨hp,l⟩ := cl.2 x hx nz.ne'
      have out : p x ∈ S \ B :=
        mem_sdiff.mpr ⟨hp,fun h => (not_le.mpr l) (prior (mem_filter.mp h).2)⟩
      have inside : ∀ y ∈ B, y ≠ x → p y ∈ B ∧ p y < y := by
        intro y hy ne
        obtain ⟨a,b⟩ := mem_filter.mp hy
        cases b with
        | self => exact (ne rfl).elim
        | down lt h => exact ⟨mem_filter.mpr ⟨(cl.2 _ a (by omega)).1,h⟩,lt⟩
      have t := Schedule.push sched sdiff_disjoint (B := B) big small root out l inside
      rw [sdiff_union_of_subset sub] at t
      rw [card_sdiff_of_subset sub] at nb
      refine ⟨q+1,t,?_⟩
      change K ≤ B.card at big
      rw [Nat.add_mul,one_mul]; omega
    have light : ∀ z ∈ children p S 0, (cone p S z).card < K := by
      intro z hz
      obtain ⟨u,_,l⟩ := mem_filter.mp hz
      exact lt_of_not_ge fun h => ex ⟨z,mem_filter.mpr ⟨u,l,h⟩⟩
    have eq : cone p S 0 = S := filter_true_of_mem (allRoot cl)
    have b := bound cl (deg 0) light
    rw [eq] at b
    exact ⟨0,.start cl b,by simpa using card_pos.mpr (show S.Nonempty from ⟨0,cl.1⟩)⟩
theorem shallow {S : Finset ℕ} {r d : ℕ} (f : ℕ → ℕ)
    (step : ∀ i ∈ S, i ≠ r → p i ∈ S ∧ p i < i ∧ f i = f (p i)+1)
    (deg : ∀ i, (children p S i).card ≤ d) (R : ℕ) :
    (S.filter fun i => f i < R).card ≤ (d+1)^R := by
  induction R with
  | zero => simp
  | succ R ih =>
    let A := S.filter fun i => f i < R
    have sub : (S.filter fun i => f i < R+1) ⊆ insert r (A.biUnion (children p S)) := by
      intro i h
      obtain ⟨a,b⟩ := mem_filter.mp h
      by_cases e : i = r
      · exact mem_insert.mpr (.inl e)
      obtain ⟨s,t,u⟩ := step i a e
      exact mem_insert.mpr (.inr (mem_biUnion.mpr ⟨p i,mem_filter.mpr ⟨s,by omega⟩,
        mem_filter.mpr ⟨a,rfl,t⟩⟩))
    have b := card_biUnion_le.trans (sum_le_sum (s := A) fun i _ => deg i)
    rw [sum_const,smul_eq_mul] at b
    have v := b.trans (Nat.mul_le_mul_right d ih)
    have u : 0 < (d+1)^R := by positivity
    rw [pow_succ,Nat.mul_add,Nat.mul_one]
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by omega))
end StarCut
namespace StarLocal
open Finset StarWalk StarStop
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {L : ℕ}
abbrev size (V : Type) [Fintype V] : ℝ := Fintype.card V
structure Window (V : Type) [Fintype V] where
  N : V → Finset V
  sym : ∀ x y, y ∈ N x ↔ x ∈ N y
  β : ℝ
  D : ℝ
  θ : ℝ
  k : ℕ
  pos : 0 < size V
  db : 0 < β
  low : β ≤ D - θ
  spread : ∀ x, |((N x).card : ℝ) - D * size V| ≤ θ * size V
  co : ∀ x y, k ≤ (N x ∩ N y).card
namespace Window
variable (w : Window V)
def r := 1 / (w.β * size V)
def δ := (w.k : ℝ) * w.β / size V
theorem deg (x : V) : w.β * size V ≤ ((w.N x).card : ℝ) := by
  have h := (abs_le.mp (w.spread x)).1
  linarith [mul_le_mul_of_nonneg_right w.low w.pos.le]
theorem live (x : V) : (w.N x).Nonempty := by
  apply card_pos.mp
  exact_mod_cast (mul_pos w.db w.pos).trans_le (w.deg x)
theorem volume :
    w.β * size V ^ 2 ≤ vol w.N ∧ vol w.N ≤ size V ^ 2 ∧
    |vol w.N - w.D * size V ^ 2| ≤ w.θ * size V ^ 2 := by
  have a := sum_le_sum (s := univ) fun x _ => w.deg x
  have b := sum_le_sum (s := univ) fun x _ =>
    (show ((w.N x).card : ℝ) ≤ size V by exact_mod_cast card_le_univ _)
  have c := (abs_sum_le_sum_abs (fun x => ((w.N x).card : ℝ) - w.D * size V) univ).trans
    (sum_le_sum fun x _ => w.spread x)
  simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at a b c
  change |vol w.N - size V * (w.D * size V)| ≤ size V * (w.θ * size V) at c
  rw [show size V * (w.D * size V) = w.D * size V ^ 2 by ring,
      show size V * (w.θ * size V) = w.θ * size V ^ 2 by ring] at c
  exact ⟨by unfold vol size; linarith, by unfold vol size; linarith,c⟩
theorem vpos : 0 < vol w.N :=
  (mul_pos w.db (pow_pos w.pos 2)).trans_le w.volume.1
def π := degreeLaw w.N w.vpos
def P := walk w.N w.live
theorem capπ (x : V) : w.π.p x ≤ w.r := by
  have hm := w.pos
  have hb := w.db
  change ((w.N x).card : ℝ) / vol w.N ≤ 1 / (w.β * size V)
  rw [div_le_div_iff₀ w.vpos (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right
    (show ((w.N x).card : ℝ) ≤ size V by exact_mod_cast card_le_univ _)
    (by positivity)).trans (by linarith [w.volume.1])
theorem flat (x : V) : |w.π.p x - 1 / size V| ≤ 2 * w.θ * w.r := by
  have hm := w.pos
  have hb := w.db
  have hθ : 0 ≤ w.θ := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (w.spread x)) hm
  have d := abs_le.mp (w.spread x)
  have e := abs_le.mp w.volume.2.2
  change |((w.N x).card : ℝ) / vol w.N - 1 / size V| ≤ 2*w.θ*(1/(w.β*size V))
  have hv := w.vpos
  rw [show ((w.N x).card : ℝ)/vol w.N - 1/size V = (((w.N x).card : ℝ)*size V - vol w.N)/(vol w.N*size V) by field_simp,abs_div,abs_of_pos (mul_pos hv hm),
    div_le_iff₀ (by positivity)]
  calc
    _ ≤ 2*w.θ*size V^2 := by
      rw [abs_le]; constructor <;>
        linarith [mul_le_mul_of_nonneg_right d.1 hm.le,mul_le_mul_of_nonneg_right d.2 hm.le]
    _ ≤ _ := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left w.volume.1 hθ]
theorem seed (ρ : Law V) (h : ∀ x, ρ.p x ≤ w.r) (x : V) :
    |ρ.p x - w.π.p x| ≤ (1/w.β^2)*w.π.p x := by
  have hm := w.pos
  have hb := w.db
  have hv := w.vpos
  calc
    _ ≤ w.r := by rw [abs_le]; constructor <;> linarith [h x,w.capπ x,ρ.pos x,w.π.pos x]
    _ ≤ _ := by
      change 1/(w.β*size V) ≤ 1/w.β^2 * (((w.N x).card : ℝ)/vol w.N)
      field_simp
      nlinarith [w.volume.2.1,mul_le_mul_of_nonneg_right (w.deg x) hm.le]
theorem external (A : Finset V) (ha : w.β * size V ≤ (A.card : ℝ)) :
    ∃ h : A.Nonempty, ∀ x, (uniform A h).p x ≤ w.r := by
  have h := mul_pos w.db w.pos
  refine ⟨card_pos.mp (by exact_mod_cast h.trans_le ha),fun x => ?_⟩
  simp only [uniform,r]
  split
  · exact one_div_le_one_div_of_le h ha
  · exact (one_div_pos.mpr h).le
structure Order (L : ℕ) where
  par : ℕ → ℕ
  depth : ℕ → ℕ
  zero : depth 0 = 0
  prior : ∀ i, 0 < i → i < L → par i < i
  inc : ∀ i, 0 < i → i < L → depth i = depth (par i) + 1
variable (o : Order L) (v : V) (ρ : Law V)
def raw := paths v (kernel (L := L) v o.par ρ w.P) L
def rel (B : ℝ) (i : ℕ) := (1-w.δ)^(o.depth i / 2) * B
end Window
end
end StarLocal
namespace StarLocal
open Finset StarWalk StarStop
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {L : ℕ}
theorem witness (p : Law V) (E : V → Prop) (x : V) (hx : 0 < p.p x) (ex : E x) :
    0 < StarEdge.mass p.p E := by
  unfold StarEdge.mass
  exact sum_pos' (fun i _ => by split <;> simp [p.pos]) ⟨x,mem_univ _,by simpa [ex]⟩
def used (a : Tape L V) := univ.image a
omit [Fintype V] in
theorem used_iff (v : V) (a : Tape L V) (x : V) :
    x ∈ used a ↔ StarEdge.hit (read v) L x a := by
  simp only [used,mem_image,mem_univ,true_and,StarEdge.hit]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i,i.isLt,by simp [StarWalk.read]⟩
  rintro ⟨i,hi,h⟩
  exact ⟨⟨i,hi⟩,by simpa [StarWalk.read,hi] using h⟩
omit [Fintype V] in
theorem distinct (v : V) (a : Tape L V) (hc : ¬StarEdge.clash (read v) L a) :
    Function.Injective a := by
  intro i j e
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact (hc ⟨j,j.isLt,i,h,by simpa [StarWalk.read] using e.symm⟩).elim
  · exact Fin.ext h
  exact (hc ⟨i,i.isLt,j,h,by simpa [StarWalk.read] using e⟩).elim
def after (A : Finset V) (a : Tape L V) :=
  ((A \ used a).card : ℝ) / ((univ \ used a).card : ℝ) - A.card / size V
theorem deletion (v : V) (A : Finset V) (a : Tape L V) (inj : Function.Injective a) :
    ((univ \ used a).card : ℝ) = size V - L ∧
    ((A \ used a).card : ℝ) = A.card - removed (read v) L A a := by
  have he (S : Finset V) : ((S \ used a).card : ℝ) = S.card - ((S ∩ used a).card : ℝ) := by
    rw [show S \ used a = S \ (S ∩ used a) by ext; simp,
        card_sdiff_of_subset inter_subset_left,Nat.cast_sub (card_le_card inter_subset_left)]
  rw [he,he,univ_inter,removed,sum_boole,
      show A.filter (fun x => StarEdge.hit (read v) L x a) = A ∩ used a by
        ext; simp [used_iff v]]
  simp [used,card_image_of_injective _ inj,size]
namespace Window
variable (w : Window V) (o : Order L) (v : V) (ρ : Law V)
def err (B : ℝ) (i : ℕ) := (w.rel o B i + 2*w.θ)*w.r
theorem limit (rootCap : ∀ x, ρ.p x ≤ w.r) :
    StarEdge.Cap (w.raw o v ρ).p (read v) L w.r :=
  tree_cap v o.par ρ w.N w.live w.r rootCap
    (fun x => one_div_le_one_div_of_le (mul_pos w.db w.pos) (w.deg x))
variable (rootCap : ∀ x, ρ.p x ≤ w.r) (small : StarEdge.pairs L * w.r < 1)
def sample (rootCap : ∀ x, ρ.p x ≤ w.r) (small : StarEdge.pairs L * w.r < 1) :=
  reject (w.raw o v ρ) (StarEdge.clash (read v) L)
    (feasible _ v w.r (one_div_pos.mpr (mul_pos w.db w.pos)).le
      (w.limit o v ρ rootCap) small)
include rootCap small
def bill (B : ℝ) := (L : ℝ)*(w.r*(StarEdge.pairs L*w.r)/(1-StarEdge.pairs L*w.r)) +
  ∑ i ∈ range L, w.err o B i
end Window
end
end StarLocal
namespace StarHost
open StarLocal StarWalk StarStop Finset
open scoped Classical
noncomputable section
local instance (priority := 2100) freeEq {V : Type} : DecidableEq V := fun x y => Classical.propDecidable (x = y)
variable {H S I : Type}
def part (W A : Finset H) := W.attach.filter (fun x => x.val ∈ A)
theorem count (W A : Finset H) : (part W A).card = (W ∩ A).card := by
  unfold part
  rw [filter_attach (fun x => x ∈ A) W,card_map,card_attach]
  congr 1
def frac (W A : Finset H) := ((W ∩ A).card : ℝ) / W.card
def test (J : H → Finset H) : H ⊕ (H × H) → Finset H
| .inl x => J x
| .inr (x,y) => J x ∩ J y
def dev (W : S → Finset H) (T : I → Finset H) (ref : I → ℝ)
    (i : I) (s : S) := frac (W s) (T i) - ref i
def nearGraph (W : Finset H) (J : H → Finset H) (x : W) := part W (J x.val)
theorem adj (W : Finset H) (J : H → Finset H) (x y : W) :
    y ∈ nearGraph W J x ↔ y.val ∈ J x.val := by simp [nearGraph,part]
theorem tests (W : Finset H) (J : H → Finset H)
    (sym : ∀ x y, y ∈ J x ↔ x ∈ J y)
    (ref : H ⊕ (H × H) → ℝ) (D β u B : ℝ) (k : ℕ)
    (pos : 0 < (W.card : ℝ)) (db : 0 < β) (low : β ≤ D-(u+B))
    (base : ∀ x, |ref (.inl x) - D| ≤ u)
    (code : ∀ x y, (k : ℝ) ≤ (ref (.inr (x,y))-B)*W.card)
    (ok : ∀ i, |frac W (test J i) - ref i| ≤ B) :
    (∃ w : Window W, w.N = nearGraph W J ∧ w.D = D ∧ w.θ = u+B ∧
      w.β = β ∧ w.k = k) ∧
    ∀ a : H, β * size W ≤ ((part W (J a)).card : ℝ) := by
  have m : size W = (W.card : ℝ) := by simp [size]
  have e (x : H) : |((part W (J x)).card : ℝ) - D*size W| ≤ (u+B)*size W := by
    have h := (abs_sub_le (frac W (J x)) (ref (.inl x)) D).trans
      (add_le_add (ok (.inl x)) (base x))
    have a := mul_le_mul_of_nonneg_right h pos.le
    rw [count,m]
    unfold frac at a
    rw [show ((W ∩ J x).card : ℝ) - D*W.card =
       (((W ∩ J x).card : ℝ) / W.card - D)*W.card by
          rw [sub_mul,div_mul_cancel₀ _ pos.ne'],abs_mul,abs_of_pos pos,add_comm u]
    exact a
  refine ⟨⟨⟨nearGraph W J,?_,β,D,u+B,k,m.symm ▸ pos,db,low,fun x => e x.val,?_⟩,
    rfl,rfl,rfl,rfl,rfl⟩,fun a => ?_⟩
  · intro x y
    rw [adj,adj,sym]
  · intro x y
    have he : nearGraph W J x ∩ nearGraph W J y = part W (J x.val ∩ J y.val) := by
      ext; simp [nearGraph,part]
    have cf := congrArg Finset.card he
    rw [count] at cf
    refine le_trans ?_ (le_of_eq cf.symm)
    have h := (abs_le.mp (ok (.inr (x.val,y.val)))).1
    change -B ≤ frac W (J x.val ∩ J y.val) - _ at h
    have h' : ref (.inr (x.val,y.val)) - B ≤ frac W (J x.val ∩ J y.val) := by linarith
    exact_mod_cast (code x.val y.val).trans ((le_div_iff₀ pos).mp h')
  have a' := (abs_le.mp (e a)).1
  linarith [mul_le_mul_of_nonneg_right low (show 0 ≤ size W by rw [m]; exact pos.le)]
variable {L : ℕ}
def erase (W : Finset H) (a : Tape L W) :=
  (univ \ used a).image (fun x : W => x.val)
theorem erase_eq (W : Finset H) (a : Tape L W) :
    erase W a = W \ (used a).image (fun x : W => x.val) := by
  unfold erase
  rw [image_sdiff _ _ Subtype.val_injective]
  congr 1
  ext x
  exact ⟨fun h => by obtain ⟨y,_,rfl⟩ := mem_image.mp h; exact y.property,
    fun h => mem_image.mpr ⟨⟨x,h⟩,mem_univ _,rfl⟩⟩
theorem update (W A : Finset H) (a : Tape L W) :
    frac (erase W a) A - frac W A = after (part W A) a := by
  have eq : erase W a ∩ A =
      (part W A \ used a).image (fun x : W => x.val) := by
    ext x
    simp only [erase,mem_inter,mem_image,mem_sdiff,mem_univ,true_and,part,
      mem_filter,mem_attach]
    constructor
    · rintro ⟨⟨y,u,rfl⟩,v⟩
      exact ⟨y,⟨v,u⟩,rfl⟩
    rintro ⟨y,⟨v,u⟩,rfl⟩
    exact ⟨⟨y,u,rfl⟩,v⟩
  simp only [frac,eq,after,card_image_of_injective _ Subtype.val_injective,
    count,size,Fintype.card_coe]
  rw [erase,card_image_of_injective _ Subtype.val_injective]
theorem link (J : H → Finset H) (W : Finset H) (x : H) (h : (part W (J x)).Nonempty)
    (y : W) (hy : 0 < (uniform _ h).p y) : y.val ∈ J x := by
  by_contra no
  simp [uniform,part,no] at hy
end
end StarHost
namespace StarRun
open StarHost StarLocal StarWalk StarStop Finset
open scoped Classical
noncomputable section
variable {S V H I : Type} [Fintype S] [Fintype V]
def push (p : Law V) (f : V → S) : Law S where
  p s := StarEdge.mass p.p (fun v => f v = s)
  pos _ := StarEdge.nonneg p.pos _
  total := by
    unfold StarEdge.mass
    rw [sum_comm]
    simp [p.total]
theorem pushmean (p : Law V) (f : V → S) (g : S → ℝ) :
    mean (push p f) g = mean p (fun v => g (f v)) := by
  simp only [mean,push,StarEdge.mass,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp
theorem preimage (p : Law V) (f : V → S) (s : S) (hs : 0 < (push p f).p s) :
    ∃ v, 0 < p.p v ∧ f v = s := by
  obtain ⟨v,h⟩ := positive_term _ (show 0 < ∑ v, if f v = s then p.p v else 0 from hs)
  split at h
  · exact ⟨v,h,by assumption⟩
  exact False.elim (by linarith)
structure Move (W : S → Finset H) (s : S) where
  L : ℕ
  o : Window.Order L
  w : Window (W s)
  v : W s
  ρ : Law (W s)
  cap : ∀ x, ρ.p x ≤ w.r
  small : StarEdge.pairs L * w.r < 1
  spare : (L : ℝ) < size (W s)
  B : ℝ
  bpos : 0 ≤ B
  start : ∀ x, |ρ.p x - w.π.p x| ≤ B*w.π.p x
  next : Tape L (W s) → S
  free : ∀ a, 0 < (w.sample o v ρ cap small).p a → W (next a) = erase (W s) a
namespace Move
variable {W : S → Finset H} {s : S} (m : Move W s)
def q := m.w.sample m.o m.v m.ρ m.cap m.small
def step := push m.q m.next
def toll := size (W s)*m.w.bill m.o m.B / (size (W s)-m.L)
def noise := (m.L : ℝ)/(size (W s)-m.L)
end Move
variable (W : S → Finset H) (T : I → Finset H) (ref : I → ℝ) (R : S → ℝ)
  (M : ℕ → (s : S) → Option (Move W s))
def process (j : ℕ) (s : S) : Law S :=
  match M j s with
  | none => pureLaw s
  | some m => m.step
def put (_ : ℕ) (_ t : S) := t
end
end StarRun
namespace StarPairs
open StarWalk StarStop Finset
open scoped Classical
noncomputable section
variable {S V I : Type} [Fintype S] [Fintype V]
  (K : ℕ → S → Law V) (U : ℕ → S → V → S)
  (Y : I → S → ℝ) (R : S → ℝ) (s₀ : S) (keep : S → Prop)
def alive := univ.filter (fun s => keep s ∧ ¬bad Y R s)
def stay (j : ℕ) (s : S) := StarEdge.mass (K j s).p (fun v => keep (U j s v))
def loss (j : ℕ) := ∑ s ∈ alive Y R keep, (stopped K U Y R s₀ j).p s *
  StarEdge.mass (K j s).p (fun v => keep (U j s v) ∧ bad Y R (U j s v))
def liveMass (j : ℕ) := ∑ s ∈ alive Y R keep, (stopped K U Y R s₀ j).p s
end
end StarPairs
namespace StarMasks
open Finset StarWalk
open scoped Classical
noncomputable section
variable {H : Type} [Fintype H] [Fintype (Equiv.Perm H)]
def permLaw (H : Type) [Fintype (Equiv.Perm H)] : Law (Equiv.Perm H) :=
  uniform univ ⟨1,mem_univ _⟩
def inclusion (A B : Finset H) (x y : H) :=
  StarEdge.mass (permLaw H).p (fun σ => σ x ∈ A ∧ σ y ∈ B)
end
end StarMasks
namespace StarBudget
open StarLocal StarRun StarWalk Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {L : ℕ} (w : Window V) (o : Window.Order L)
variable {S H : Type} {W : S → Finset H} {s : S} (m : Move W s)
def curve (b₀ : ℝ) (a b : ℕ → ℝ) : ℕ → ℝ
| 0 => b₀
| j+1 => (1+b j)*curve b₀ a b j + a j
end
end StarBudget
namespace StarTree
open StarLocal StarWalk Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {L : ℕ} (o : Window.Order L) (v x y : V)
def arc (i : ℕ) (a : Tape L V) := read v (o.par i) a = x ∧ read v i a = y
def present (i : ℕ) (a : Tape L V) := arc o v x y i a ∨ arc o v y x i a
def indices (L : ℕ) := (range L).erase 0
omit [Fintype V] in
theorem unique (a : Tape L V) (ha : Function.Injective a) (i j : ℕ)
    (hi : i ∈ indices L) (hj : j ∈ indices L)
    (e : present o v x y i a) (f : present o v x y j a) : i = j := by
  have u := mem_range.mp (mem_erase.mp hi).2
  have t := mem_range.mp (mem_erase.mp hj).2
  have p := o.prior i (Nat.pos_of_ne_zero (mem_erase.mp hi).1) u
  have q := o.prior j (Nat.pos_of_ne_zero (mem_erase.mp hj).1) t
  have eq (b c : ℕ) (h : b < L) (k : c < L) (r : read v b a = read v c a) : b = c :=
    congrArg Fin.val (ha (show a ⟨b,h⟩ = a ⟨c,k⟩ by simpa [StarWalk.read,h,k] using r))
  rcases e with e|e <;> rcases f with f|f
  · exact eq i j u t (e.2.trans f.2.symm)
  · have := eq i _ u (q.trans t) (e.2.trans f.1.symm)
    have := eq j _ t (p.trans u) (f.2.trans e.1.symm)
    omega
  · have := eq i _ u (q.trans t) (e.2.trans f.1.symm)
    have := eq j _ t (p.trans u) (f.2.trans e.1.symm)
    omega
  exact eq i j u t (e.2.trans f.2.symm)
theorem exclusive (q : Law (Tape L V)) (ne : x ≠ y)
    (inj : ∀ a, 0 < q.p a → Function.Injective a) :
    StarEdge.mass q.p (fun a => ∃ i ∈ indices L, present o v x y i a) =
    ∑ i ∈ indices L, (StarEdge.mass q.p (arc o v x y i) + StarEdge.mass q.p (arc o v y x i)) := by
  unfold StarEdge.mass
  simp only [← sum_add_distrib]
  rw [sum_comm (s := indices L)]
  apply sum_congr rfl
  intro a _
  rcases (q.pos a).eq_or_lt with h|h
  · simp [← h]
  by_cases ex : ∃ i ∈ indices L, present o v x y i a
  · rw [if_pos ex]
    obtain ⟨i,hi,hit⟩ := ex
    rw [sum_eq_single_of_mem i hi]
    · rcases hit with e|e
      · have no : ¬arc o v y x i a := fun f => ne (e.1.symm.trans f.1)
        simp [e,no]
      have no : ¬arc o v x y i a := fun f => ne (f.1.symm.trans e.1)
      simp [e,no]
    intro j hj hjne
    have no : ¬present o v x y j a := fun f => hjne (unique o v x y a (inj a h) j i hj hi f hit)
    simp [not_or.mp no |>.1,not_or.mp no |>.2]
  rw [if_neg ex]
  symm
  apply sum_eq_zero
  intro i hi
  have no : ¬present o v x y i a := fun f => ex ⟨i,hi,f⟩
  simp [not_or.mp no |>.1,not_or.mp no |>.2]
end
end StarTree
namespace StarState
open StarRun StarLocal StarHost StarWalk Finset
open scoped Classical
noncomputable section
variable {H : Type} {n L : ℕ}
abbrev State (n : ℕ) (H : Type) := Fin (n+1) × Finset H × (Fin n → H)
def pool (s : State n H) := s.2.1
def place (s : State n H) (b : Fin L ↪ Fin n) (a : Tape L (pool s)) (u : Fin n) : H :=
  if h : ∃ i, b i = u then (a h.choose).val else s.2.2 u
def grow (s : State n H) (t : s.1.val < n) (b : Fin L ↪ Fin n) (a : Tape L (pool s)) :
    State n H := (⟨s.1.val+1,by omega⟩,erase (pool s) a,place s b a)
variable (s : State n H) (b : Fin L ↪ Fin n) (a : Tape L (pool s))
theorem newLabel (i : Fin L) : place s b a (b i) = (a i).val := by
  have e : ∃ j, b j = b i := ⟨i,rfl⟩
  rw [place,dif_pos e,b.injective e.choose_spec]
theorem oldLabel (u : Fin n) (h : u ∉ univ.image b) :
    place s b a u = s.2.2 u := by
  simp only [mem_image,mem_univ,true_and] at h
  rw [place,dif_neg h]
theorem preserve (D : Finset (Fin n)) (old : Set.InjOn s.2.2 ↑D)
    (free : ∀ i ∈ D, s.2.2 i ∉ pool s)
    (fresh : Disjoint D (univ.image b)) (good : Function.Injective a) :
    Set.InjOn (place s b a) ↑(D ∪ univ.image b) ∧
    ∀ i ∈ D ∪ univ.image b, place s b a i ∉ erase (pool s) a := by
  have prev (i) (h : i ∈ D) := oldLabel s b a i (disjoint_left.mp fresh h)
  constructor
  · intro i hi j hj e
    rcases mem_union.mp hi with u|u <;> rcases mem_union.mp hj with v|v
    · rw [prev _ u,prev _ v] at e
      exact old u v e
    · obtain ⟨y,_,rfl⟩ := mem_image.mp v
      rw [prev _ u,newLabel] at e
      exact (free _ u (e.symm ▸ (a y).property)).elim
    · obtain ⟨x,_,rfl⟩ := mem_image.mp u
      rw [prev _ v,newLabel] at e
      exact (free _ v (e ▸ (a x).property)).elim
    obtain ⟨x,_,rfl⟩ := mem_image.mp u
    obtain ⟨y,_,rfl⟩ := mem_image.mp v
    rw [newLabel,newLabel] at e
    exact congrArg b (good (Subtype.ext e))
  intro i hi h
  rw [erase_eq] at h
  rcases mem_union.mp hi with u|u
  · rw [prev _ u] at h
    exact free _ u (mem_sdiff.mp h).1
  obtain ⟨x,_,rfl⟩ := mem_image.mp u
  rw [newLabel] at h
  exact (mem_sdiff.mp h).2 (mem_image.mpr ⟨a x, by
    rw [used_iff (a x)]
    exact ⟨x,x.isLt,by simp [StarWalk.read]⟩,rfl⟩)
def beginLaw (s : State n H) (J : H → Finset H) (w : Window (pool s))
    (external : Option (Fin n))
    (ok : ∀ x, w.β * size (pool s) ≤ ((part (pool s) (J x)).card : ℝ)) :
    Law (pool s) :=
  match external with
  | none => w.π
  | some i => uniform (part (pool s) (J (s.2.2 i)))
      (w.external _ (ok (s.2.2 i))).choose
def make (s : State n H) (t : s.1.val < n) (b : Fin L ↪ Fin n)
    (o : Window.Order L) (J : H → Finset H) (w : Window (pool s))
    (external : Option (Fin n)) (v : pool s)
    (ok : ∀ x, w.β * size (pool s) ≤ ((part (pool s) (J x)).card : ℝ))
    (small : StarEdge.pairs L*w.r < 1) (spare : (L : ℝ) < size (pool s)) :
    Move pool s where
  L := L
  o := o
  w := w
  v := v
  ρ := beginLaw s J w external ok
  cap := by
    cases external with
    | none => exact w.capπ
    | some i => exact (w.external _ (ok (s.2.2 i))).choose_spec
  small := small
  spare := spare
  B := if external = none then 0 else 1/w.β^2
  bpos := by split <;> positivity
  start := by
    cases external with
    | none => simp [beginLaw]
    | some i =>
      simp only [reduceCtorEq,if_false]
      exact w.seed _ (w.external _ (ok (s.2.2 i))).choose_spec
  next := grow s t b
  free := fun _ _ => rfl
end
end StarState
namespace StarBridge
open StarRun StarLocal StarHost StarWalk StarStop StarPairs Finset
open scoped Classical
noncomputable section
variable {S H : Type} [Fintype S] {W : S → Finset H} {s : S} (m : Move W s)
variable {I V : Type} [Fintype V] (K : ℕ → S → Law V) (U : ℕ → S → V → S)
  (Y : I → S → ℝ) (R : S → ℝ) (s₀ : S) (keep : S → Prop)
def support (j : ℕ) := (alive Y R keep).filter fun a => 0 < (stopped K U Y R s₀ j).p a
end
end StarBridge
noncomputable section
namespace StarFive
open Finset SimpleGraph
open scoped Classical
variable {k n m d K q : ℕ} {p : ℕ → ℕ} {G : SimpleGraph (Fin k)} {B : Finset (Fin k)}
def Linked (G : SimpleGraph (Fin k)) (S : Finset (Fin k)) :=
  ∀ H : SimpleGraph (Fin k), (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → H.Adj x y) →
  ∀ x ∈ S, ∀ y ∈ S, H.Reachable x y
lemma link_step {G : SimpleGraph (Fin k)} {S : Finset (Fin k)} {x y : Fin k}
    (lk : Linked G S) (hx : x ∈ S) (xy : G.Adj x y) : Linked G (insert y S) := by
  intro H h
  have old := lk H fun i hi j hj => h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
  have conn : ∀ z ∈ insert y S, H.Reachable x z := by
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact (h x (mem_insert_of_mem hx) _ (mem_insert_self _ _) xy).reachable
    · exact old x hx z hz
  exact fun i hi j hj => (conn i hi).symm.trans (conn j hj)
lemma unique_old {G : SimpleGraph (Fin k)} {S : Finset (Fin k)} {x y : Fin k}
    (tree : G.IsTree) (lk : Linked G S) (hx : x ∈ S) (hy : y ∉ S) (xy : G.Adj x y)
    (z : Fin k) (hz : z ∈ S) (zy : G.Adj z y) : z = x := by
  by_contra ne
  let H := G.deleteEdges {s(x,y)}
  have o : H.Reachable x z := by
    refine lk H ?_ x hx z hz
    intro i hi j hj ij
    refine deleteEdges_adj.mpr ⟨ij,?_⟩
    rintro (e : s(i,j) = s(x,y))
    rcases Sym2.eq_iff.mp e with ⟨_,rfl⟩|⟨rfl,_⟩ <;> contradiction
  have u : H.Adj z y := by
    refine deleteEdges_adj.mpr ⟨zy,?_⟩
    rintro (e : s(z,y) = s(x,y))
    rcases Sym2.eq_iff.mp e with ⟨h,_⟩|⟨h,_⟩
    · exact ne h
    · exact zy.ne h
  have bridge : ¬ H.Reachable x y := isAcyclic_iff_forall_adj_isBridge.mp tree.isAcyclic xy
  exact bridge (o.trans u.reachable)
lemma within {G : SimpleGraph (Fin k)} {S B : Finset (Fin k)}
    (link : Linked G B) (ne : S.Nonempty) (sub : S ⊆ B) (neq : S ≠ B) :
    ∃ x ∈ S, ∃ y ∈ B \ S, G.Adj x y := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨y,hy,ny⟩ := not_subset.mp (show ¬ B ⊆ S from fun h => neq (Subset.antisymm sub h))
  let H : SimpleGraph (Fin k) :=
    { Adj := fun u v => G.Adj u v ∧ u ∈ B ∧ v ∈ B
      symm := ⟨fun _ _ a => ⟨a.1.symm,a.2.2,a.2.1⟩⟩
      loopless := ⟨fun _ a => a.1.ne rfl⟩ }
  have reach : H.Reachable x y := link H (fun _ hu _ hv e => ⟨e,hu,hv⟩) x (sub hx) y hy
  by_contra ho
  have shut (u v : Fin k) (e : H.Adj u v) (h : u ∈ S) : v ∈ S := by
    by_contra hv
    exact ho ⟨u,h,v,mem_sdiff.mpr ⟨e.2.2,hv⟩,e.1⟩
  have step {u v : Fin k} (w : H.Walk u v) : u ∈ S → v ∈ S := by
    induction w with
    | nil => exact id
    | cons a _ ih => exact fun hu => ih (shut _ _ a hu)
  exact ny (step reach.some hx)
structure Listing (G : SimpleGraph (Fin k)) (B : Finset (Fin k)) (m : ℕ)
    (f : ℕ → Fin k) (p : ℕ → ℕ) : Prop where
  sub : (range m).image f ⊆ B
  conn : Linked G ((range m).image f)
  inj : Set.InjOn f ↑(range m)
  parent : ∀ j < m, 0 < j → p j < j ∧ ∀ i < j, G.Adj (f i) (f j) ↔ i = p j
theorem listCore (t : G.IsTree) (lk : Linked G B) (ne : B.Nonempty)
    (hm : 0 < m) (le : m ≤ B.card) : ∃ f p, Listing G B m f p := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases z : m = 0
    · subst m
      obtain ⟨x,hx⟩ := ne
      refine ⟨fun _ => x,fun _ => 0,?_,?_,?_,?_⟩
      · simpa using hx
      · simp [Linked]
      · intro i hi j hj _
        simp only [mem_coe,mem_range] at hi hj
        omega
      · intro j hj h; omega
    obtain ⟨f,p,u⟩ := ih (by omega) (by omega)
    let S := (range m).image f
    have sz : S.card = m := (card_image_of_injOn u.inj).trans (card_range m)
    obtain ⟨x,hx,y,hy,e⟩ := within lk
      (show S.Nonempty from card_pos.mp (by omega)) u.sub (by intro eq; rw [eq] at sz; omega)
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨yb,ys⟩ := mem_sdiff.mp hy
    let g := Function.update f m y
    have old (i) (hi : i < m) : g i = f i := Function.update_of_ne hi.ne _ _
    have new : g m = y := Function.update_self _ _ _
    have eq : (range (m+1)).image g = insert y S := by
      rw [range_add_one,image_insert,new]
      exact congrArg (insert y) (image_congr fun i hi => old i (mem_range.mp hi))
    refine ⟨g,Function.update p m a,?_,?_,?_,?_⟩
    · rw [eq]; exact insert_subset yb u.sub
    · rw [eq]; exact link_step u.conn (mem_image_of_mem _ ha) e
    · apply injOn_of_card_image_eq
      rw [eq,card_insert_of_notMem ys,sz,card_range]
    intro j hj pos
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · rw [Function.update_self,new]
      refine ⟨mem_range.mp ha,fun i hi => ?_⟩
      rw [old _ hi]
      exact ⟨fun adj => u.inj (mem_range.mpr hi) ha
        (unique_old t u.conn (mem_image_of_mem _ ha) ys e _ (mem_image_of_mem _ (mem_range.mpr hi)) adj),
        fun b => b.symm ▸ e⟩
    rw [Function.update_of_ne lt.ne,old _ lt]
    obtain ⟨b,c⟩ := u.parent j lt pos
    refine ⟨b,fun i hi => ?_⟩
    rw [old _ (hi.trans lt)]
    exact c i hi
theorem Listing.degree {f : ℕ → Fin k} (u : Listing G B m f p) (deg : G.maxDegree ≤ d)
    (i : ℕ) : (StarCut.children p (range m) i).card ≤ d := by
  let C := StarCut.children p (range m) i
  have sub : C.image f ⊆ G.neighborFinset (f i) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b,c⟩ := mem_filter.mp hj
    exact (G.mem_neighborFinset _ _).mpr (((u.parent j (mem_range.mp a) (by omega)).2 i c).mpr b.symm)
  have h := card_le_card sub
  rw [card_image_of_injOn (u.inj.mono (show (↑C : Set ℕ) ⊆ ↑(range m) from
    fun _ hj => (mem_filter.mp hj).1)),card_neighborFinset_eq_degree] at h
  exact h.trans ((G.degree_le_maxDegree _).trans deg)
def height (p : ℕ → ℕ) (i : ℕ) : ℕ :=
  if h : p i < i then height p (p i) + 1 else 0
termination_by i
structure Piece (p : ℕ → ℕ) (D V : Finset ℕ) (r : ℕ) : Prop where
  root : r ∈ V
  dis : Disjoint D V
  ext : r ≠ 0 → p r ∈ D ∧ p r < r
  inner : ∀ i ∈ V, i ≠ r → p i ∈ V ∧ p i < i
variable {D V S : Finset ℕ} {r : ℕ}
def idx (V : Finset ℕ) (i : ℕ) : ℕ :=
  if h : i < V.card then (V.orderIsoOfFin rfl ⟨i,h⟩).val else 0
def rankIn (V : Finset ℕ) (x : ℕ) : ℕ :=
  if h : x ∈ V then ((V.orderIsoOfFin rfl).symm ⟨x,h⟩).val else 0
theorem idx_mem (i : ℕ) (hi : i < V.card) : idx V i ∈ V := by
  rw [idx,dif_pos hi]
  exact Subtype.property _
theorem rank_mem {x : ℕ} (hx : x ∈ V) : rankIn V x < V.card := by
  rw [rankIn,dif_pos hx]
  exact Fin.isLt _
theorem undo {x : ℕ} (hx : x ∈ V) : idx V (rankIn V x) = x := by
  rw [idx,dif_pos (rank_mem hx)]
  simp [rankIn,hx]
theorem sorted {i j : ℕ} (hi : i < V.card) (hj : j < V.card) :
    idx V i < idx V j ↔ i < j := by
  rw [idx,dif_pos hi,idx,dif_pos hj]
  exact (V.orderIsoOfFin rfl).lt_iff_lt
theorem Piece.first (b : Piece p D V r) : idx V 0 = r := by
  have a := card_pos.mpr (show V.Nonempty from ⟨r,b.root⟩)
  by_contra ne
  obtain ⟨c,e⟩ := b.inner _ (idx_mem 0 a) ne
  have z := (sorted (rank_mem c) a).mp (by rw [undo c]; exact e)
  omega
def localPar (p : ℕ → ℕ) (V : Finset ℕ) (i : ℕ) := rankIn V (p (idx V i))
theorem Piece.parent (b : Piece p D V r) (i : ℕ) (pos : 0 < i) (hi : i < V.card) :
    localPar p V i < i ∧ idx V (localPar p V i) = p (idx V i) := by
  have ne := (sorted (pos.trans hi) hi).mpr pos
  rw [b.first] at ne
  obtain ⟨a,c⟩ := b.inner _ (idx_mem _ hi) ne.ne'
  exact ⟨(sorted (rank_mem a) hi).mp (by rw [undo a]; exact c),undo a⟩
def Piece.order (b : Piece p D V r) : StarLocal.Window.Order V.card where
  par := localPar p V
  depth := height (localPar p V)
  zero := by rw [height]; simp
  prior := fun i a c => (b.parent i a c).1
  inc := fun i a c => by rw [height,dif_pos (b.parent i a c).1]
theorem idx_inj (V : Finset ℕ) : Set.InjOn (idx V) ↑(range V.card) := by
  intro i hi j hj e
  have a := mem_range.mp hi
  have c := mem_range.mp hj
  exact le_antisymm (le_of_not_gt fun h => ((sorted c a).mpr h).ne e.symm)
    (le_of_not_gt fun h => ((sorted a c).mpr h).ne e)
theorem Piece.shallow (b : Piece p D V r) (sub : V ⊆ S)
    (deg : ∀ i, (StarCut.children p S i).card ≤ d) (R : ℕ) :
    ((range V.card).filter fun i => b.order.depth i < R).card ≤ (d+1)^R := by
  apply StarCut.shallow (r := 0) (p := localPar p V) b.order.depth
  · intro i hi ne
    have a := mem_range.mp hi
    have c := b.order.prior i (by omega) a
    exact ⟨mem_range.mpr (c.trans a),c,b.order.inc i (by omega) a⟩
  intro i
  let C := StarCut.children (localPar p V) (range V.card) i
  have incl : C.image (idx V) ⊆ StarCut.children p S (idx V i) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨u,v,w⟩ := mem_filter.mp hj
    have a := mem_range.mp u
    refine mem_filter.mpr ⟨sub (idx_mem j a),?_,(sorted (w.trans a) a).mpr w⟩
    rw [← (b.parent j (by omega) a).2,v]
  have z := (card_le_card incl).trans (deg _)
  rw [card_image_of_injOn ((idx_inj V).mono (show (↑C : Set ℕ) ⊆ ↑(range V.card) from
    fun _ hj => (mem_filter.mp hj).1))] at z
  exact z
structure Calendar (p : ℕ → ℕ) (d K : ℕ) (S : Finset ℕ) (m : ℕ) where
  past : ℕ → Finset ℕ
  block : ℕ → Finset ℕ
  root : ℕ → ℕ
  start : past 0 = ∅
  finish : past m = S
  advance : ∀ j < m, past (j+1) = past j ∪ block j
  valid : ∀ j < m, Piece p (past j) (block j) (root j)
  first : ∀ j < m, root j = 0 ↔ j = 0
  low : ∀ j < m, 0 < j → K ≤ (block j).card
  high : ∀ j < m, (block j).card ≤ 1+d*K
theorem calendar (h : StarCut.Schedule p d K S q) :
    Nonempty (Calendar p d K S (q+1)) := by
  induction h with
  | @start S cl hi =>
    refine ⟨⟨fun j => if j = 0 then ∅ else S,fun _ => S,fun _ => 0,
      rfl,rfl,?_,?_,?_,?_,fun _ _ => hi⟩⟩
    · intro j hj; obtain rfl : j = 0 := by omega
      simp
    · intro j hj; obtain rfl : j = 0 := by omega
      exact ⟨cl.1,disjoint_empty_left _,fun e => (e rfl).elim,cl.2⟩
    · intro j hj; omega
    · intro j hj pos; omega
  | @push S V q x prev dis lo hi r out lt inner ih =>
    obtain ⟨a⟩ := ih
    let D := fun j => if j ≤ q+1 then a.past j else S ∪ V
    let W := fun j => if j < q+1 then a.block j else V
    let y := fun j => if j < q+1 then a.root j else x
    refine ⟨⟨D,W,y,by simp [D,a.start],by simp [D],?_,?_,?_,?_,?_⟩⟩
    · intro j hj
      by_cases h : j < q+1
      · simp only [D,W,if_pos h,if_pos (show j ≤ q+1 by omega),
          if_pos (show j+1 ≤ q+1 by omega),a.advance j h]
      obtain rfl : j = q+1 := by omega
      simp [D,W,a.finish]
    · intro j hj
      by_cases h : j < q+1
      · simpa only [D,W,y,if_pos h,if_pos h.le] using a.valid j h
      obtain rfl : j = q+1 := by omega
      simp only [D,W,y,le_refl,if_true,lt_self_iff_false,if_false,a.finish]
      exact ⟨r,dis,fun _ => ⟨out,lt⟩,inner⟩
    · intro j hj
      unfold y
      split
      · exact a.first j (by omega)
      omega
    · intro j hj pos
      unfold W
      split
      · exact a.low j (by omega) pos
      exact lo
    · intro j hj
      unfold W
      split
      · exact a.high j (by omega)
      exact hi
namespace Calendar
variable (a : Calendar p d K S m)
theorem mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ m) : a.past i ⊆ a.past j := by
  induction j, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ j _ ih =>
    rw [a.advance j (by omega)]
    exact (ih (by omega)).trans subset_union_left
theorem bound {i : ℕ} (hi : i ≤ m) : a.past i ⊆ S :=
  (a.mono hi le_rfl).trans (le_of_eq a.finish)
theorem enters {j : ℕ} (hj : j < m) : a.block j ⊆ a.past (j+1) := by
  rw [a.advance j hj]
  exact subset_union_right
theorem volume (i : ℕ) (hi : i ≤ m) :
    ∑ j ∈ range i, (a.block j).card = (a.past i).card := by
  induction i with
  | zero => simp [a.start]
  | succ i ih =>
    rw [sum_range_succ,ih (by omega),a.advance i hi,card_union_of_disjoint (a.valid i hi).dis]
include a in
theorem steps : m ≤ S.card := by
  have z := a.volume m le_rfl
  rw [a.finish] at z
  rw [← z]
  simpa using sum_le_sum (s := range m) (f := fun _ => 1)
    (g := fun j => (a.block j).card) fun j hj =>
      card_pos.mpr (show (a.block j).Nonempty from ⟨_,(a.valid j (mem_range.mp hj)).root⟩)
end Calendar
theorem program (t : G.IsTree) (lk : Linked G B) (ne : B.Nonempty)
    (deg : G.maxDegree ≤ d) (K : ℕ) :
    ∃ f p q, Listing G B B.card f p ∧ (range B.card).image f = B ∧
      Nonempty (Calendar p d K (range B.card) (q+1)) ∧ q*K < B.card := by
  have pos := card_pos.mpr ne
  obtain ⟨f,p,u⟩ := listCore t lk ne pos le_rfl
  have cl : StarCut.Closed p (range B.card) := by
    refine ⟨mem_range.mpr pos,fun i hi ni => ?_⟩
    have a := mem_range.mp hi
    have b := (u.parent i a (by omega)).1
    exact ⟨mem_range.mpr (b.trans a),b⟩
  obtain ⟨q,r,s⟩ := StarCut.splitTree _ cl d K (u.degree deg)
  rw [card_range] at s
  exact ⟨f,p,q,u,eq_of_subset_of_card_le u.sub
    (by rw [card_image_of_injOn u.inj,card_range]),calendar r,s⟩
theorem whole (t : G.IsTree) (deg : G.maxDegree ≤ d) (K : ℕ) :
    ∃ f p q, Listing G univ k f p ∧ (range k).image f = univ ∧
      Nonempty (Calendar p d K (range k) (q+1)) ∧ q*K < k := by
  have lk : Linked G univ := by
    intro H h x _ y _
    exact (t.connected.preconnected x y).mono (show G ≤ H from
      fun i j e => h i (mem_univ _) j (mem_univ _) e)
  obtain ⟨x⟩ := t.connected.nonempty
  simpa using program t lk ⟨x, mem_univ _⟩ deg K
end StarFive
namespace StarFive
open Finset SimpleGraph
open scoped Classical
variable {k d : ℕ} {G : SimpleGraph (Fin k)} {B : Finset (Fin k)}
end StarFive
end
namespace StarFive
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ}
end
end StarFive
namespace StarFive
open StarLocal StarHost Finset
open scoped Classical
noncomputable section
variable {H : Type}
end
end StarFive
namespace StarBatch
open StarWalk StarMasks Finset
open scoped Classical
noncomputable section
variable {H S T : Type} [Fintype S]
def charge (I X : Finset H) : ℝ := (I ∩ X).card
theorem upper (p : Law S) (f g : S → ℝ) (h : ∀ s, f s ≤ g s) :
    mean p f ≤ mean p g :=
  sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (p.pos s)
variable [Fintype H] [Fintype (Equiv.Perm H)]
def weight (A B : Finset H) : ℝ :=
  (A.card*(B.card : ℝ) - (A ∩ B).card) /
    ((Fintype.card H : ℝ) * (Fintype.card H - (1:ℝ)))
open StarLocal StarTree
def joint (K : Equiv.Perm H → Law S) : Law (Equiv.Perm H × S) where
  p z := (permLaw H).p z.1 * (K z.1).p z.2
  pos z := mul_nonneg ((permLaw H).pos _) ((K z.1).pos _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, Law.total, mul_one]
end
end StarBatch
namespace StarPrefix
open StarWalk StarLocal StarTree StarBatch Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {L : ℕ}
    (w : Window V) (o : Window.Order L) (v : V)
    (ρ : Law V) (rc : ∀ x, ρ.p x ≤ w.r) (small : StarEdge.pairs L*w.r < 1)
def cost (i : ℕ) :=
  w.r^2*(StarEdge.pairs L*w.r)/(1-StarEdge.pairs L*w.r) +
    (w.rel o (1/w.β^2) (o.par i) + w.θ/w.D)/vol w.N
def rate {L : ℕ} := 2*((L-1 : ℕ) : ℝ)/(w.D*size V^2)
def fee := 2*(∑ i ∈ indices L, cost w o i)
def hit (x : V) (I : Finset V) (a : Tape L V) :=
  I.filter fun y => ∃ i ∈ indices L, present o v x y i a
end
end StarPrefix
namespace StarPrefix
open StarWalk StarLocal StarTree StarBatch StarRun Finset
open scoped Classical
noncomputable section
variable {T S H : Type} [Fintype T] [Fintype S]
def independent (p : T → Law S) : Law (T → S) where
  p f := ∏ t, (p t).p (f t)
  pos f := prod_nonneg fun t _ => (p t).pos _
  total := by
    rw [← Fintype.prod_sum (fun t => (p t).p)]
    simp [Law.total]
variable [Fintype H]
structure Piece (H : Type) where
  W : Finset H
  L : ℕ
  hl : 0 < L
  w : Window W
  hd : 0 < w.D
  o : Window.Order L
  v : W
  ρ : Law W
  cap : ∀ x, ρ.p x ≤ w.r
  small : StarEdge.pairs L*w.r < 1
namespace Piece
variable (b : Piece H)
def law := b.w.sample b.o b.v b.ρ b.cap b.small
def ceiling := max 0 (rate (L := b.L) b.w + fee b.w b.o)
def graph (a : Tape b.L b.W) (x : H) : Finset H :=
  univ.filter fun y => ∃ hx : x ∈ b.W, ∃ hy : y ∈ b.W,
    (⟨y,hy⟩ : b.W) ∈ b.w.N ⟨x,hx⟩ ∧
      ∃ i ∈ indices b.L, present b.o b.v ⟨x,hx⟩ ⟨y,hy⟩ i a
def proposal := push b.law b.graph
end Piece
variable [Fintype (Equiv.Perm H)]
abbrev Draw (T H : Type) := T → H → Finset H
def kernelOf (b : T → Equiv.Perm H → Piece H) (σ : Equiv.Perm H) :=
  independent (fun t => (b t σ).proposal)
def removed (f : Draw T H) (x : H) := univ.biUnion (fun t => f t x)
end
end StarPrefix
namespace StarPrefix
open StarWalk StarLocal StarBatch StarStop Finset
open scoped Classical
noncomputable section
variable {H S T : Type} [Fintype H] [Fintype S] [Fintype T] [Fintype (Equiv.Perm H)]
abbrev Outcome (T H : Type) := Equiv.Perm H × Draw T H
def bill (J : H → Finset H) (n : ℝ) (i : H × H) (z : Outcome T H) :=
  (charge (J i.1 ∩ J i.2) (removed z.2 i.1) +
   charge (J i.1 ∩ J i.2) (removed z.2 i.2))/n
def kernelAt (B : ℕ → S → T → Equiv.Perm H → Piece H) (j : ℕ) (s : S) :=
  joint (kernelOf (B j s))
end
end StarPrefix
namespace StarPrefix
open StarWalk StarLocal StarBatch StarRun Finset
open scoped Classical
noncomputable section
variable {H S T : Type}
def pieceOf {W : S → Finset H} {s : S} (m : Move W s)
    (hl : 0 < m.L) (hd : 0 < m.w.D) : Piece H :=
  ⟨W s,m.L,hl,m.w,hd,m.o,m.v,m.ρ,m.cap,m.small⟩
variable [Fintype T] [Fintype H] [Fintype (Equiv.Perm H)]
def drift (b : T → Equiv.Perm H → Piece H) (J : H → Finset H)
    (n : ℝ) (i : H × H) (z : Outcome T H) :=
  bill J n i z - mean (joint (kernelOf b)) (bill J n i)
end
end StarPrefix
namespace StarSurvival
open Finset StarWalk StarHost StarRun StarStop StarLocal StarPrefix
open scoped Classical
noncomputable section
variable {S H I : Type} [Fintype S] {W : S → Finset H} {s : S}
def risk (m : Move W s) :=
  2*m.w.bill m.o m.B + max ((m.L : ℝ)^2*m.w.r^2/(1-StarEdge.pairs m.L*m.w.r))
    ((m.L*(1/size (W s)))^2)
def overhead (m : Move W s) :=
  risk m * (size (W s) / (size (W s)-m.L))^2
def area (W : S → Finset H) (x y : H) (t : S) :=
  if x ∈ W t ∧ y ∈ W t then 1/(size (W t))^2 else 0
def credit (W : S → Finset H) (x y : H) (B : S → ℝ) (s : S) :=
  area W x y s / Real.exp (B s)
variable (W : S → Finset H) (M : ℕ → (s : S) → Option (Move W s))
  (Y : I → S → ℝ) (R : S → ℝ) (s₀ : S)
end
end StarSurvival
namespace StarSurvival
open Finset StarWalk StarRun StarLocal StarPrefix StarBatch
open scoped Classical
noncomputable section
variable {S H : Type} [Fintype S] [Fintype H]
abbrev Hist (S H : Type) := S × (H → Finset H)
structure Turn (W : S → Finset H) (s : S) where
  m : Move W s
  hl : 0 < m.L
  hd : 0 < m.w.D
variable {W : S → Finset H} {s : S}
namespace Turn
variable (t : Turn W s)
def piece := pieceOf t.m t.hl t.hd
def toll := t.piece.ceiling * size (W s)^2
def draw : Law (Hist S H) :=
  push t.m.q (fun a => (t.m.next a,t.piece.graph a))
end Turn
def joinDraw (a b : Hist S H) : Hist S H := (b.1,fun x => a.2 x ∪ b.2 x)
def value (W : S → Finset H) (x y : H) (B Q : S → ℝ) (a : Hist S H) :=
  (if y ∈ a.2 x then (1:ℝ) else 0) + credit W x y B a.1 * Q a.1
structure Pays (t : Turn W s) (B Q : S → ℝ) : Prop where
  inc : ∀ u, 0 < t.m.step.p u → overhead t.m ≤ B u - B s
  debit : ∀ u, 0 < t.m.step.p u → Q u ≤ Q s - Real.exp (B s)*t.toll
structure Plan (S H : Type) [Fintype S] where
  W : S → Finset H
  start : S
  turn : ℕ → (s : S) → Option (Turn W s)
  B : S → ℝ
  Q : S → ℝ
  pos : ∀ s, 0 ≤ Q s
  ok : ∀ j s t, turn j s = some t → Pays t B Q
namespace Plan
variable (p : Plan S H)
def K (j : ℕ) (a : Hist S H) : Law (Hist S H) :=
  match p.turn j a.1 with
  | none => pureLaw (a.1,fun _ => ∅)
  | some t => t.draw
def paths (n : ℕ) :=
  run (pureLaw (p.start,fun _ => ∅)) p.K (fun _ => joinDraw) n
def price := (1 / size (p.W p.start)^2 / Real.exp (p.B p.start)) * p.Q p.start
end Plan
omit [Fintype S] [Fintype H] in
theorem tollFormula (t : Turn W s) :
    t.toll = max 0 (2*((t.m.L-1 : ℕ) : ℝ)/t.m.w.D +
      fee t.m.w t.m.o * size (W s)^2) := by
  have hp := t.m.w.pos
  change max 0 (2*((t.m.L-1 : ℕ) : ℝ)/(t.m.w.D*size (W s)^2) +
    fee t.m.w t.m.o) * size (W s)^2 = _
  rw [max_mul_of_nonneg _ _ (sq_nonneg _),zero_mul,add_mul,
      div_mul_eq_mul_div]
  congr 2
  rw [mul_div_mul_right _ _ (pow_ne_zero _ hp.ne')]
end
end StarSurvival
namespace StarSurvival
open StarWalk StarRun StarBatch StarLocal StarPrefix Finset
open scoped Classical
noncomputable section
variable {S H T : Type} [Fintype S] [Fintype H] [Fintype T] [Fintype (Equiv.Perm H)]
abbrev Family (S H T : Type) [Fintype S] := T → Equiv.Perm H → Plan S H
abbrev Sample (S H T : Type) := T → Hist S H
abbrev Z (S H T : Type) := Equiv.Perm H × Sample S H T
def kernel (p : Family S H T) (N : T → ℕ) (σ : Equiv.Perm H) :=
  independent fun t => (p t σ).paths (N t)
def unionAt (f : Sample S H T) (x : H) := StarPrefix.removed (fun t => (f t).2) x
structure Masked (p : Family S H T) (A : T → Finset H) (c : T → ℝ) : Prop where
  inside : ∀ t σ u, u ∈ (p t σ).W (p t σ).start → σ u ∈ A t
  cap : ∀ t σ, (p t σ).price ≤ c t
def loadPair (J : H → Finset H) (n : ℝ) (i : H × H) (z : Z S H T) :=
  (charge (J i.1 ∩ J i.2) (unionAt z.2 i.1) + charge (J i.1 ∩ J i.2) (unionAt z.2 i.2))/n
def centered (p : Family S H T) (N : T → ℕ) (J : H → Finset H)
    (n : ℝ) (i : H × H) (z : Z S H T) :=
  loadPair J n i z - mean (joint (kernel p N)) (loadPair J n i)
def extra (J : ℕ → H → Finset H) (z : ℕ → Z S H T) (u : H) (i : ℕ) : ℝ :=
  ((J i u \ unionAt (z i).2 u) \ J (i+1) u).card
end
end StarSurvival
namespace StarSurvival
open Finset StarWalk StarRun StarBatch StarLocal StarPrefix Real
open scoped Classical
noncomputable section
variable {S H : Type} [Fintype S] {W : S → Finset H} {s : S}
def marks (m : Move W s) (L : Finset (Fin m.L)) (a : Tape m.L (W s)) (x : H) :=
  ∃ i ∈ L, (a i).val = x
def hazard (m : Move W s) (L : Finset (Fin m.L)) :=
  (L.card : ℝ) * (m.w.r / (1-StarEdge.pairs m.L*m.w.r))
def slope := Real.exp 1 - 1
structure Recorder (p : Plan S H) where
  L : ℕ → (s : S) → (t : Turn p.W s) → Finset (Fin t.m.L)
  hits : H → S → ℝ
  spent : S → ℝ
  zero : ∀ x, hits x p.start - slope * spent p.start = 0
  step : ∀ j s t, p.turn j s = some t → ∀ a, 0 < t.m.q.p a → ∀ x,
    hits x (t.m.next a) - slope * spent (t.m.next a) ≤
      hits x s - slope * spent s +
      (if marks t.m (L j s t) a x then 1 else 0) - slope * hazard t.m (L j s t)
variable [Fintype H] (p : Plan S H) (r : Recorder p)
def score (x : H) (a : Hist S H) := exp (r.hits x a.1 - slope*r.spent a.1)
end
end StarSurvival
namespace StarSurvival
open StarWalk StarRun StarBatch StarLocal StarPrefix Finset
open scoped Classical
noncomputable section
variable {S H : Type} [Fintype S] [Fintype H] {b : ℕ}
def Avoid (p : Plan S H) (x y : H) :=
  ∀ j s t, p.turn j s = some t → ∀ hx : x ∈ p.W s, ∀ hy : y ∈ p.W s,
    (⟨y,hy⟩ : p.W s) ∉ t.m.w.N ⟨x,hx⟩
structure Serial (S H : Type) [Fintype S] (b : ℕ) where
  init : Hist S H
  tree : Equiv.Perm H → Fin b → Tape b (Hist S H) → Plan S H
  steps : Fin b → ℕ
  A : Fin b → Finset H
  c : Fin b → ℝ
  inside : ∀ σ i f x, x ∈ (tree σ i f).W (tree σ i f).start → σ x ∈ A i
  price : ∀ σ i f, (tree σ i f).price ≤ c i
namespace Serial
variable (q : Serial S H b)
def next (σ : Equiv.Perm H) (j : ℕ) (f : Tape b (Hist S H)) :=
  if h : j < b then (q.tree σ ⟨j,h⟩ f).paths (q.steps ⟨j,h⟩) else pureLaw q.init
def law (σ : Equiv.Perm H) := StarWalk.paths q.init (q.next σ) b
variable [Fintype (Equiv.Perm H)]
def rate := ∑ i, weight (q.A i) (q.A i) * q.c i
end Serial
end
end StarSurvival
namespace StarSurvival.Serial
open StarWalk StarBatch StarPrefix StarLocal StarHost StarStop Finset
open scoped Classical
noncomputable section
variable {S H : Type} [Fintype S] [Fintype H] [Fintype (Equiv.Perm H)] {b : ℕ}
def diff (q : Serial S H b) (J : H → Finset H) (n : ℝ) (i : H × H)
    (z : Z S H (Fin b)) := loadPair J n i z - mean (joint q.law) (loadPair J n i)
end
end StarSurvival.Serial
namespace StarSurvival.Serial
open StarWalk StarBatch StarPrefix StarLocal StarStop Finset Real
open scoped Classical
noncomputable section
variable {S H : Type} [Fintype S] [Fintype H] {b : ℕ}
structure Charges (q : Serial S H b) where
  val : Equiv.Perm H → ℕ → H → Hist S H → ℝ
  recd : ∀ σ i f, Recorder (q.tree σ i f)
  agree : ∀ σ i f x z,
    val σ i.val x z = (recd σ i f).hits x z.1 - slope*(recd σ i f).spent z.1
variable {q : Serial S H b} (a : Charges q)
def costTo (σ : Equiv.Perm H) (x : H) (n : ℕ) (f : Tape b (Hist S H)) :=
  ∑ j ∈ range n, a.val σ j x (read q.init j f)
variable [Fintype (Equiv.Perm H)]
variable {U I : Type} [Fintype U] [Fintype I]
    (P : ℕ → U → Serial S H b) (A : ∀ j s, Charges (P j s))
    (F : ℕ → U → Z S H (Fin b) → U) (Y : I → U → ℝ) (R : U → ℝ)
    (s₀ : U) (V : H → U → ℝ)
def outer (j : ℕ) (s : U) := joint (P j s).law
def Tracks (A : ∀ j s, Charges (P j s)) (n : ℕ) :=
  ∀ j < n, ∀ s, ¬bad Y R s → ∀ x z, 0 < (outer P j s).p z →
    V x (F j s z) - V x s ≤ costTo (A j s) z.1 x b z.2
end
end StarSurvival.Serial
namespace StarSurvival
open StarWalk StarRun StarBatch StarPrefix StarLocal StarState Finset
open scoped Classical
noncomputable section
variable {H U : Type} {n L : ℕ}
def flagged (D : Finset U) (g : U → H) (x : H) : ℝ :=
  if ∃ i ∈ D, g i = x then 1 else 0
def links (D : Finset U) (g : U → H) (E : U → Finset U) (x : H) :=
  (D.filter fun i => g i = x).biUnion fun i => (E i).image g
variable {S T : Type} [Fintype T]
end
end StarSurvival
namespace StarSurvival
open StarWalk StarRun StarBatch StarPrefix StarLocal StarTree Finset Real
open scoped Classical
noncomputable section
variable {S H : Type} {W : S → Finset H} {s : S}
theorem overheadBound (m : Move W s) (half : 2*(m.L : ℝ) ≤ size (W s))
    (d : ℝ) (hr : risk m ≤ d) (hd : 0 ≤ d) :
    overhead m ≤ 4*d := by
  have hp := sub_pos.mpr m.spare
  have a : size (W s) / (size (W s)-m.L) ≤ 2 := by
    rw [div_le_iff₀ hp]
    linarith
  have b : 0 ≤ size (W s) / (size (W s)-m.L) := div_nonneg m.w.pos.le hp.le
  rw [mul_comm 4]
  exact mul_le_mul hr (by nlinarith : (size (W s) / (size (W s)-m.L))^2 ≤ 4)
    (sq_nonneg _) hd
variable [Fintype S]
structure Schedule (S H : Type) [Fintype S] where
  W : S → Finset H
  start : S
  turn : ℕ → (s : S) → Option (Turn W s)
  clock : S → ℕ
  len : ℕ
  r : ℕ → ℝ
  c : ℕ → ℝ
  rp : ∀ i, 0 ≤ r i
  cp : ∀ i, 0 ≤ c i
  zero : clock start = 0
  endAt : ∀ u, clock u ≤ len
  progress : ∀ j s t, turn j s = some t → ∀ u, 0 < t.m.step.p u →
      clock u = clock s + 1
  riskCap : ∀ j s t, turn j s = some t → overhead t.m ≤ r (clock s)
  costCap : ∀ j s t, turn j s = some t → t.toll ≤ c (clock s)
namespace Schedule
variable (a : Schedule S H)
def burn (u : S) := ∑ i ∈ range (a.clock u), a.r i
def factor := exp (∑ i ∈ range a.len, a.r i)
def left (u : S) :=
  a.factor * ((∑ i ∈ range a.len, a.c i) - ∑ i ∈ range (a.clock u), a.c i)
def plan : Plan S H where
  W := a.W
  start := a.start
  turn := a.turn
  B := a.burn
  Q := a.left
  pos u := mul_nonneg (exp_pos _).le (sub_nonneg.mpr
    (sum_le_sum_of_subset_of_nonneg (range_mono (a.endAt u)) (fun i _ _ => a.cp i)))
  ok j s t eq := by
    constructor
    · intro u hu
      rw [burn,burn,a.progress j s t eq u hu,sum_range_succ,add_sub_cancel_left]
      exact a.riskCap j s t eq
    · intro u hu
      have h : exp (a.burn s) ≤ a.factor :=
        exp_le_exp.mpr (sum_le_sum_of_subset_of_nonneg (range_mono (a.endAt s))
          (fun i _ _ => a.rp i))
      have le := mul_le_mul_of_nonneg_left (a.costCap j s t eq) (exp_pos (a.burn s)).le
      have v := le.trans (mul_le_mul_of_nonneg_right h (a.cp (a.clock s)))
      rw [left,left,a.progress j s t eq u hu,sum_range_succ]
      linarith
end Schedule
end
end StarSurvival
namespace StarEarly
open Finset SimpleGraph Real
open scoped Classical
noncomputable section
variable {k n : ℕ}
theorem smallExp (x : ℝ) (hx : 0 ≤ x) (h : x ≤ 1/200) :
    exp x ≤ 1 + 1.01*x := by
  have e := add_one_le_exp (-x)
  rw [exp_neg] at e
  have a := mul_le_mul_of_nonneg_right e (exp_pos x).le
  rw [inv_mul_cancel₀ (exp_pos x).ne'] at a
  apply le_of_mul_le_mul_left _ (show 0 < -x+1 by linarith)
  nlinarith
def pot (p : Fin n → ℝ) := ∑ x, exp (p x)
theorem pick (p : Fin n → ℝ) (b : Fin n → Finset (Fin n)) (A : Finset (Fin n))
    (hne : A.Nonempty) (few : ∀ x, 101*(b x).card ≤ 18*A.card)
    (v : ℝ) (h : 0 ≤ v) (hv : v ≤ 1/200) :
    ∃ y ∈ A, pot (fun x => p x + if y ∈ b x then v else 0) ≤ pot p * exp (0.185*v) := by
  apply exists_le_of_sum_le hne
  unfold pot
  rw [sum_comm]
  conv_rhs => enter [2, y]; rw [sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro x _
  simp only [exp_add,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have l : ((A.filter fun y => y ∈ b x).card : ℝ)*101 ≤ (A.card : ℝ)*18 := by
    have aux : (A.filter fun y => y ∈ b x) ⊆ b x := fun _ hy => (mem_filter.mp hy).2
    exact_mod_cast (show (A.filter fun y => y ∈ b x).card *101 ≤ A.card*18 by
      have := card_le_card aux
      have := few x
      omega)
  calc
    _ ≤ ∑ y ∈ A, (1 + if y ∈ b x then 1.01*v else 0) := by
      apply sum_le_sum
      intro y _
      split
      · exact smallExp v h hv
      · simp
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter]
      simp only [sum_const,nsmul_eq_mul]
      have hw := mul_le_mul_of_nonneg_right l h
      have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (0.185*v)) (Nat.cast_nonneg (α := ℝ) A.card)
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) A.card) h]
def score (b : Fin n → Finset (Fin n)) (w : Fin k → ℕ) (t : ℝ)
    (P : Finset (Fin k)) (f : Fin k → Fin n) (x : Fin n) :=
  ∑ i ∈ P, if f i ∈ b x then t*(w i : ℝ) else 0
theorem seed (G : SimpleGraph (Fin k)) (b : Fin n → Finset (Fin n))
    (sym : ∀ x y, x ∈ b y → y ∈ b x)
    (c : ℕ) (bc : ∀ x, (b x).card ≤ c)
    (w : Fin k → ℕ) (t : ℝ) (tp : 0 < t) (tw : ∀ i, t*w i ≤ 1/200)
    (kn : k ≤ n)
    (leaf : ∀ P : Finset (Fin k), P.Nonempty → ∃ i ∈ P, ∃ r : Fin k,
      ∀ j ∈ P, G.Adj i j → j = r)
    (P : Finset (Fin k)) (size : 119*c+18*P.card ≤ 18*n) :
    ∃ f : Fin k → Fin n, Function.Injective f ∧
      (∀ i ∈ P, ∀ j ∈ P, G.Adj i j → f i ∉ b (f j)) ∧
      pot (score b w t P f) ≤ n * exp (0.185*t*(∑ i ∈ P, (w i : ℝ))) := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with he|ne
    · subst P
      refine ⟨Fin.castLE kn,Fin.castLE_injective kn,by simp,?_⟩
      simp [pot,score]
    obtain ⟨i,hi,r,hr⟩ := leaf P ne
    let Q := P.erase i
    have ss : Q ⊂ P := erase_ssubset hi
    have lt := card_lt_card ss
    obtain ⟨f,hf,old,hpot⟩ := ih Q ss (by omega)
    let B := (Q.image f) ∪ b (f r)
    let A := univ \ B
    have base : n ≤ A.card + (Q.card+c) := by
      have s := card_union_le (Q.image f) (b (f r))
      rw [card_image_of_injective _ hf] at s
      have d : A.card + B.card = n := by
        rw [show A = univ \ B from rfl,card_sdiff_add_card_eq_card (subset_univ _)]
        simp
      unfold B at d
      have := bc (f r)
      omega
    obtain ⟨y,hy,bal⟩ := pick (score b w t Q f) b A (card_pos.mp (by omega))
      (fun x => by have := bc x; omega) (t*w i) (by positivity) (tw i)
    let F := Equiv.swap (f i) y ∘ f
    have fi : F i = y := by simp [F]
    have miss := (mem_sdiff.mp hy).2
    have fix (j) (hj : j ∈ Q) : F j = f j := by
      have a : f j ≠ f i := fun e => (mem_erase.mp hj).1 (hf e)
      have z : f j ≠ y := fun e => miss (mem_union_left _ (mem_image.mpr ⟨j,hj,e⟩))
      exact Equiv.swap_apply_of_ne_of_ne a z
    have ok (j) (hj : j ∈ P) (e : G.Adj i j) : F i ∉ b (F j) := by
      rw [fi,fix j (mem_erase.mpr ⟨e.ne.symm,hj⟩),hr j hj e]
      exact fun a => miss (mem_union_right _ a)
    refine ⟨F,(Equiv.swap _ _).injective.comp hf,?_,?_⟩
    · intro a ha j hj e
      by_cases ai : a = i
      · subst a; exact ok j hj e
      by_cases ji : j = i
      · subst j; exact fun h => ok a ha e.symm (sym _ _ h)
      have x : a ∈ Q := mem_erase.mpr ⟨ai,ha⟩
      have z : j ∈ Q := mem_erase.mpr ⟨ji,hj⟩
      rw [fix a x,fix j z]
      exact old a x j z e
    have eq : score b w t P F = fun x => score b w t Q f x +
        if y ∈ b x then t*w i else 0 := by
      funext x
      unfold score
      rw [← sum_erase_add _ _ hi,fi]
      congr 1
      exact sum_congr rfl fun j hj => by rw [fix j hj]
    rw [eq,← sum_erase_add _ _ hi]
    refine bal.trans ((mul_le_mul_of_nonneg_right hpot (exp_pos _).le).trans ?_)
    rw [mul_assoc,← exp_add,mul_add]
    exact le_of_eq (by unfold Q; ring_nf)
end
end StarEarly
namespace StarEarly
open Finset SimpleGraph Real
open scoped Classical
noncomputable section
variable {k n : ℕ}
def high (G : SimpleGraph (Fin k)) := univ.filter fun i => 3 < G.degree i
def exc (G : SimpleGraph (Fin k)) (i : Fin k) := G.degree i - 3
theorem partner (G : SimpleGraph (Fin k)) (b : Fin n → Finset (Fin n))
    (sym : ∀ x y, x ∈ b y → y ∈ b x) (c : ℕ) (bc : ∀ x, (b x).card ≤ c)
    (f : Fin k → Fin n) (hf : Function.Injective f)
    (i : Fin k) (lo : i ∉ high G)
    (bound : 6*c+4+(high G).card+
      (∑ j ∈ high G, if f j ∈ b (f i) then exc G j else 0) < k) :
    ∃ j, j ∉ high G ∧ j ≠ i ∧ ¬ G.Adj i j ∧
      (∀ r, G.Adj i r → f j ∉ b (f r)) ∧ (∀ r, G.Adj j r → f i ∉ b (f r)) := by
  let T := fun x => univ.filter fun j => f j ∈ b x
  have thin (x) : (T x).card ≤ c := by
    rw [← card_image_of_injective _ hf]
    refine (card_le_card ?_).trans (bc x)
    rintro _ hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hj).2
  have small : (G.neighborFinset i).card ≤ 3 := by
    simpa [high] using lo
  let X := (G.neighborFinset i).biUnion fun r => T (f r)
  let Y := (T (f i)).biUnion (fun x => G.neighborFinset x)
  have lx : X.card ≤ 3*c := by
    refine card_biUnion_le.trans ?_
    exact (sum_le_sum (g := fun _ => c) (fun r _ => thin (f r))).trans
      (by simpa using Nat.mul_le_mul_right c small)
  have ly : Y.card ≤ 3*c + ∑ j ∈ high G, if f j ∈ b (f i) then exc G j else 0 := by
    refine card_biUnion_le.trans ?_
    simp only [card_neighborFinset_eq_degree]
    calc
      _ ≤ ∑ r ∈ T (f i), (3 + exc G r) := sum_le_sum fun r _ => by unfold exc; omega
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm,← sum_filter]
        apply Nat.add_le_add (Nat.mul_le_mul_left 3 (thin _))
        rw [← sum_filter_of_ne (p := fun j => 3 < G.degree j) (fun j _ h => by
          unfold exc at h; omega)]
        apply sum_le_sum_of_subset
        exact fun j hj => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩,
          (mem_filter.mp (mem_filter.mp hj).1).2⟩
  let Z := high G ∪ insert i (G.neighborFinset i ∪ (X ∪ Y))
  have z : Z.card < (univ : Finset (Fin k)).card := by
    simp only [Z,card_univ,Fintype.card_fin]
    have := card_union_le (high G) (insert i (G.neighborFinset i ∪ (X ∪ Y)))
    have := card_insert_le i (G.neighborFinset i ∪ (X ∪ Y))
    have := card_union_le (G.neighborFinset i) (X ∪ Y)
    have := card_union_le X Y
    omega
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card z
  simp only [Z,mem_union,mem_insert,not_or,mem_neighborFinset] at hj
  refine ⟨j,hj.1,hj.2.1,hj.2.2.1,?_,?_⟩
  · exact fun r e a => hj.2.2.2.1 (mem_biUnion.mpr
      ⟨r,by simpa using e,mem_filter.mpr ⟨mem_univ _,a⟩⟩)
  · exact fun r e a => hj.2.2.2.2 (mem_biUnion.mpr
      ⟨r,mem_filter.mpr ⟨mem_univ _,sym _ _ a⟩,by simpa using e.symm⟩)
theorem repair (G : SimpleGraph (Fin k)) (b : Fin n → Finset (Fin n))
    (sym : ∀ x y, x ∈ b y → y ∈ b x) (c : ℕ) (bc : ∀ x, (b x).card ≤ c)
    (g : Fin k → Fin n) (hg : Function.Injective g)
    (fixed : ∀ i ∈ high G, ∀ j ∈ high G, G.Adj i j → g i ∉ b (g j))
    (budget : ∀ x, 6*c+4+(high G).card+
      (∑ j ∈ high G, if g j ∈ b x then exc G j else 0) < k) :
    ∃ f : Fin k → Fin n, Function.Injective f ∧ ∀ i j, G.Adj i j → f i ∉ b (f j) := by
  let Ω := univ.filter fun f : Fin k → Fin n => Function.Injective f ∧ ∀ i ∈ high G, f i = g i
  let faults (f : Fin k → Fin n) := univ.filter fun i =>
    i ∉ high G ∧ ∃ j, G.Adj i j ∧ f i ∈ b (f j)
  obtain ⟨f,hf,opt⟩ := exists_min_image Ω (fun f => (faults f).card)
    ⟨g,mem_filter.mpr ⟨mem_univ _,hg,fun _ _ => rfl⟩⟩
  obtain ⟨_,inj,key⟩ := mem_filter.mp hf
  suffices clean : ∀ i, i ∉ faults f by
    refine ⟨f,inj,?_⟩
    intro i j e a
    by_cases x : i ∈ high G
    · by_cases y : j ∈ high G
      · rw [key i x,key j y] at a
        exact fixed i x j y e a
      exact clean j (mem_filter.mpr ⟨mem_univ _,y,i,e.symm,sym _ _ a⟩)
    exact clean i (mem_filter.mpr ⟨mem_univ _,x,j,e,a⟩)
  intro i hi
  have lo := (mem_filter.mp hi).2.1
  obtain ⟨j,hj,ne,far,left,right⟩ := partner G b sym c bc f inj i lo (by
    convert budget (f i) using 2
    exact sum_congr rfl fun r hr => by rw [key r hr])
  let F := f ∘ Equiv.swap i j
  have fi : F i = f j := by simp [F]
  have fj : F j = f i := by simp [F]
  have stable (r) (ri : r ≠ i) (rj : r ≠ j) : F r = f r := by
    simp [F, Equiv.swap_apply_of_ne_of_ne ri rj]
  have hF : F ∈ Ω := mem_filter.mpr ⟨mem_univ _,inj.comp (Equiv.swap _ _).injective,
    fun r hr => (stable r (fun e => lo (e ▸ hr)) (fun e => hj (e ▸ hr))).trans (key r hr)⟩
  have safe (x r) (hx : x = i ∨ x = j) (hr : G.Adj x r) : F x ∉ b (F r) := by
    rcases hx with rfl|rfl
    · rw [fi,stable r hr.ne.symm (fun e => far (e ▸ hr))]
      exact left r hr
    · rw [fj,stable r (fun e => far (e ▸ hr.symm)) hr.ne.symm]
      exact right r hr
  have old (x) (hx : x ∈ faults F) : x ≠ i ∧ x ∈ faults f := by
    obtain ⟨_,xl,y,e,a⟩ := mem_filter.mp hx
    have nx := not_or.mp (show ¬(x = i ∨ x = j) from fun h => safe x y h e a)
    have ny := not_or.mp (show ¬(y = i ∨ y = j) from fun h => safe y x h e.symm (sym _ _ a))
    rw [stable x nx.1 nx.2,stable y ny.1 ny.2] at a
    exact ⟨nx.1,mem_filter.mpr ⟨mem_univ _,xl,y,e,a⟩⟩
  have lt : faults F ⊂ faults f :=
    ⟨fun {_} h => (old _ h).2,fun sub => (old i (sub hi)).1 rfl⟩
  exact (opt F hF).not_gt (card_lt_card lt)
end
end StarEarly
namespace StarEarly
open Finset SimpleGraph Real
open scoped Classical
noncomputable section
variable {k n d : ℕ} {G : SimpleGraph (Fin k)}
theorem strip (tree : G.IsTree) (P : Finset (Fin k)) (ne : P.Nonempty) :
    ∃ i ∈ P, ∃ r : Fin k, ∀ j ∈ P, G.Adj i j → j = r := by
  obtain ⟨f,p,q,h,eq,_⟩ := StarFive.whole tree (le_refl _) 1
  let S := (range k).filter (fun j => f j ∈ P)
  have nz : S.Nonempty := by
    obtain ⟨x,hx⟩ := ne
    obtain ⟨i,hi,e⟩ := mem_image.mp (show x ∈ (range k).image f by rw [eq];simp)
    exact ⟨i,mem_filter.mpr ⟨hi,e.symm ▸ hx⟩⟩
  let a := S.max' nz
  obtain ⟨ha,ha'⟩ := mem_filter.mp (show a ∈ S from max'_mem S nz)
  refine ⟨f a,ha',f (p a),?_⟩
  intro j hj e
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (show j ∈ (range k).image f by rw [eq];simp)
  have ia : i < a := lt_of_le_of_ne (le_max' S i (mem_filter.mpr ⟨hi,hj⟩))
    (fun w => e.ne (congrArg f w.symm))
  exact congrArg f (((h.parent a (mem_range.mp ha) (by omega)).2 i ia).mp e.symm)
theorem mass (tree : G.IsTree) (hk : 2 ≤ k) :
    3*(high G).card ≤ k ∧ (∑ i ∈ high G, exc G i) + 2*(high G).card ≤ k := by
  let : Nontrivial (Fin k) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  have h := G.sum_degrees_eq_twice_card_edges
  have s := tree.card_edgeFinset
  rw [Fintype.card_fin] at s
  have e : (∑ i ∈ high G, exc G i) + 2*(high G).card ≤ k := by
    have l : ∑ i ∈ high G, (exc G i + 2) ≤ ∑ i, (G.degree i - 1) := by
      refine (sum_le_sum (g := fun i => G.degree i - 1) ?_).trans
        (sum_le_sum_of_subset (subset_univ _))
      intro i hi
      have hhi : 3 < G.degree i := (mem_filter.mp hi).2
      unfold exc
      omega
    have pos (i : Fin k) : 1 ≤ G.degree i := by
      simpa [tree.minDegree_eq_one_of_nontrivial] using G.minDegree_le_degree i
    have u : ∑ i, (G.degree i - 1 + 1) = ∑ i, G.degree i :=
      sum_congr rfl fun i _ => Nat.sub_add_cancel (pos i)
    rw [sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm] at l
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at u
    omega
  have g : ∑ _ ∈ high G, 1 ≤ ∑ i ∈ high G, exc G i := by
    apply sum_le_sum
    intro i hi
    have hhi : 3 < G.degree i := (mem_filter.mp hi).2
    unfold exc
    omega
  simp at g
  omega
theorem dense (tree : G.IsTree) (deg : G.maxDegree ≤ d)
    (b : Fin n → Finset (Fin n)) (sym : ∀ x y, x ∈ b y → y ∈ b x)
    (c : ℕ) (bc : ∀ x, (b x).card ≤ c)
    (few : 10000*c ≤ 1001*n) (kn : k ≤ n) (near : 999*n ≤ 1000*k)
    (hn : 10000 ≤ n) (t : ℝ) (tp : 0 < t) (td : t*d ≤ 1/200)
    (big : log n ≤ t*n/500) :
    ∃ f : Fin k → Fin n, Function.Injective f ∧ ∀ i j, G.Adj i j → f i ∉ b (f j) := by
  obtain ⟨lh,le⟩ := mass tree (by omega)
  have tw (i : Fin k) : t*exc G i ≤ 1/200 := by
    apply le_trans _ td
    apply mul_le_mul_of_nonneg_left _ tp.le
    exact_mod_cast (Nat.sub_le (G.degree i) 3).trans ((G.degree_le_maxDegree _).trans deg)
  obtain ⟨g,hg,ok,hp⟩ := seed G b sym c bc (exc G) t tp tw kn (strip tree) (high G) (by omega)
  apply repair G b sym c bc g hg ok
  intro x
  have v := (single_le_sum (f := fun y => exp (score b (exc G) t (high G) g y))
    (fun y _ => (exp_pos _).le) (mem_univ x)).trans hp
  have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  conv_rhs at v => lhs; rw [← exp_log np]
  rw [← exp_add,exp_le_exp] at v
  let M := ∑ j ∈ high G, if g j ∈ b x then exc G j else 0
  have eq : score b (exc G) t (high G) g x = t*(M : ℝ) := by
    simp [M,score,mul_sum,mul_ite]
  rw [eq] at v
  have bd : (M : ℝ) ≤ n/500 + 0.185*(∑ i ∈ high G, (exc G i : ℝ)) := by
    apply le_of_mul_le_mul_left _ tp
    linarith
  have l1 : (3:ℝ)*(high G).card ≤ k := by exact_mod_cast lh
  have l2 : (∑ i ∈ high G, (exc G i : ℝ)) + 2*(high G).card ≤ k := by exact_mod_cast le
  have l3 : (10000:ℝ)*c ≤ 1001*n := by exact_mod_cast few
  have l4 : (999:ℝ)*n ≤ 1000*k := by exact_mod_cast near
  have l5 : (10000:ℝ) ≤ n := by exact_mod_cast hn
  exact_mod_cast (show (6:ℝ)*c+4+(high G).card+M < k by linarith)
end
end StarEarly
namespace StarEarly
open Finset SimpleGraph Real
open scoped Classical
noncomputable section
variable {k n d : ℕ}
def line (G : SimpleGraph (Fin n)) (x : Fin n) := univ.filter (G.Adj x)
@[simp] theorem line_iff {G : SimpleGraph (Fin n)} {x y : Fin n} : y ∈ line G x ↔ G.Adj x y := by simp [line]
theorem row {G : SimpleGraph (Fin k)} (deg : G.maxDegree ≤ d)
    (f : Fin k ↪ Fin n) (x : Fin n) : (line (G.map f) x).card ≤ d := by
  by_cases h : ∃ i, f i = x
  · obtain ⟨i,rfl⟩ := h
    have sub : line (G.map f) (f i) ⊆ (G.neighborFinset i).image f := by
      intro j hj
      obtain ⟨u,v,e,a,rfl⟩ := (map_adj f G _ _).mp (line_iff.mp hj)
      obtain rfl := f.injective a
      exact mem_image.mpr ⟨v,by simpa using e,rfl⟩
    refine (card_le_card sub).trans (card_image_le.trans ?_)
    rw [card_neighborFinset_eq_degree]
    exact (G.degree_le_maxDegree i).trans deg
  have e : line (G.map f) x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨u,_,_,a,_⟩ := (map_adj f G _ _).mp (line_iff.mp hy)
    exact h ⟨u,a⟩
  simp [e]
theorem pack (T : (i : ℕ) → SimpleGraph (Fin i)) (S : Finset ℕ)
    (data : ∀ i ∈ S, (T i).IsTree ∧ (T i).maxDegree ≤ d ∧ i ≤ n ∧ 999*n ≤ 1000*i)
    (b : Fin n → Finset (Fin n)) (sym : ∀ x y, x ∈ b y → y ∈ b x)
    (c : ℕ) (bc : ∀ x, (b x).card ≤ c)
    (few : 10000*(c+S.card*d) ≤ 1001*n)
    (hn : 10000 ≤ n) (t : ℝ) (tp : 0 < t) (td : t*d ≤ 1/200)
    (big : log n ≤ t*n/500) :
    ∃ C : ℕ → SimpleGraph (Fin n),
      (∀ i ∈ S, (∃ f : Fin i ↪ Fin n, C i = (T i).map f) ∧
        ∀ x y, (C i).Adj x y → x ∉ b y) ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (C i).edgeSet (C j).edgeSet) ∧
      ∀ x, (S.biUnion fun i => line (C i) x).card ≤ S.card*d := by
  induction S using Finset.induction_on generalizing b c with
  | empty => exact ⟨fun _ => ⊥,by simp⟩
  | @insert k S hk ih =>
    rw [card_insert_of_notMem hk,Nat.add_mul S.card 1 d,one_mul] at few
    obtain ⟨tree,deg,kn,near⟩ := data k (mem_insert_self _ _)
    obtain ⟨f,inj,ok⟩ := dense tree deg b sym c bc (by omega) kn near hn t tp td big
    let g : Fin k ↪ Fin n := ⟨f,inj⟩
    let A := (T k).map g
    let b' := fun x => b x ∪ line A x
    have sb (x y) (h : x ∈ b' y) : y ∈ b' x := by
      rcases mem_union.mp h with a|a
      · exact mem_union_left _ (sym _ _ a)
      exact mem_union_right _ (line_iff.mpr (line_iff.mp a).symm)
    have bound (x) : (b' x).card ≤ c+d :=
      (card_union_le _ _).trans (Nat.add_le_add (bc x) (row deg g x))
    obtain ⟨C,hC,sep,cost⟩ := ih (fun i hi => data i (mem_insert_of_mem hi)) b' sb (c+d)
      bound (by omega)
    let D := Function.update C k A
    have eq : D k = A := by simp [D]
    have old (i) (hi : i ∈ S) : D i = C i := Function.update_of_ne
      (show i ≠ k from fun e => hk (e ▸ hi)) _ _
    have dis (i) (hi : i ∈ S) : Disjoint (D k).edgeSet (D i).edgeSet := by
      rw [eq,old i hi]
      apply Set.disjoint_left.mpr
      rintro e he hf
      induction e using Sym2.inductionOn with
      | _ x y =>
        exact (hC i hi).2 x y hf (mem_union_right _ (line_iff.mpr
          ((A.mem_edgeSet).mp he).symm))
    refine ⟨D,?_,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|h
      · rw [eq]
        refine ⟨⟨g,rfl⟩,?_⟩
        intro x y a
        obtain ⟨u,v,e,rfl,rfl⟩ := (map_adj g (T _) _ _).mp a
        exact ok u v e
      rw [old i h]
      exact ⟨(hC i h).1,fun x y e w => (hC i h).2 x y e (mem_union_left _ w)⟩
    · intro i hi j hj ne
      rcases mem_insert.mp hi with a|a <;> rcases mem_insert.mp hj with z|z
      · exact (ne (a.trans z.symm)).elim
      · rw [a]; exact dis j z
      · rw [z]; exact (dis i a).symm
      rw [old i a,old j z]
      exact sep i a j z ne
    · intro x
      rw [biUnion_insert,eq,card_insert_of_notMem hk,Nat.add_mul S.card 1 d,one_mul,Nat.add_comm]
      refine (card_union_le _ _).trans (Nat.add_le_add (row deg g x) ?_)
      convert cost x using 2
      exact biUnion_congr rfl (fun i hi => by rw [old i hi])
theorem logBound (hn : 0 < n) (t : ℝ) (tp : 0 < t)
    (big : (1000/t)^2 ≤ n) : log n ≤ t*n/500 := by
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  have q := log_le_sub_one_of_pos (sqrt_pos.2 np)
  rw [log_sqrt np.le] at q
  have h : 1000/t ≤ √(n : ℝ) := le_sqrt_of_sq_le big
  have u := mul_le_mul_of_nonneg_right ((div_le_iff₀ tp).mp h) (sqrt_nonneg (n:ℝ))
  nlinarith [congrArg (fun a : ℝ => a*t) (sq_sqrt np.le)]
end
end StarEarly
namespace StarEarly
open Finset SimpleGraph Real
open scoped Classical
noncomputable section
variable {n d : ℕ}
def front (S : Finset ℕ) (n m : ℕ) := S.filter fun k => n-m < k
theorem frontSize (S : Finset ℕ) (m : ℕ) (le : ∀ k ∈ S, k ≤ n) :
    (front S n m).card ≤ m := by
  have s : front S n m ⊆ Ioc (n-m) n := by
    intro k hk
    obtain ⟨a,b⟩ := mem_filter.mp hk
    exact mem_Ioc.mpr ⟨b,le k a⟩
  exact (card_le_card s).trans (by rw [Nat.card_Ioc];omega)
theorem threshold (d : ℕ) (hd : 3 ≤ d) (hn : (200000*d)^2 ≤ n) :
    ∃ t : ℝ, 0 < t ∧ t*d ≤ 1/200 ∧ log n ≤ t*n/500 := by
  have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have dpn : 0 < d := by omega
  have np : 0 < n := lt_of_lt_of_le (by positivity) hn
  refine ⟨1/(200*d),by positivity,by field_simp; exact le_rfl,logBound np _ (by positivity) ?_⟩
  rw [show (1000:ℝ)/(1/(200*d)) = 200000*d by field_simp; ring]
  exact_mod_cast hn
theorem frontPack (G : SimpleGraph (Fin n)) (T : (i : ℕ) → SimpleGraph (Fin i))
    (S : Finset ℕ) (sub : S ⊆ Icc 2 n)
    (data : ∀ i ∈ S, (T i).IsTree ∧ (T i).maxDegree ≤ d)
    (hd : 3 ≤ d) (hn : (200000*d)^2 ≤ n)
    (η p : ℝ) (ep : 0 < η) (eu : η ≤ 1/1000) (pu : p ≤ 1/10)
    (reg : ∀ x, |(G.degree x : ℝ) - (1-p+3/2*η)*n| ≤ η^2*n)
    (R : Fin n → Finset (Fin n)) (sym : ∀ x y, x ∈ R y → y ∈ R x)
    (r m : ℕ) (bc : ∀ x, (R x).card ≤ r) (room : 10000*(r+m*d) ≤ n) :
    ∃ C : ℕ → SimpleGraph (Fin n),
      (∀ i ∈ front S n m, (∃ f : Fin i ↪ Fin n, C i = (T i).map f) ∧
        C i ≤ G ∧ ∀ x y, (C i).Adj x y → x ∉ R y) ∧
      (∀ i ∈ front S n m, ∀ j ∈ front S n m, i ≠ j →
        Disjoint (C i).edgeSet (C j).edgeSet) ∧
      (∀ x, ((front S n m).biUnion fun i => line (C i) x).card ≤ m*d) ∧
      (∀ i ∈ S, i ∉ front S n m → i + m ≤ n) := by
  have sz : 10000 ≤ n := le_trans (by nlinarith) hn
  have sm : 10000*m ≤ n := by
    have h : m ≤ m*d := by simpa using Nat.mul_le_mul_left m (show 1 ≤ d by omega)
    omega
  have le (i) (hi : i ∈ S) := (mem_Icc.mp (sub hi)).2
  have count := Nat.mul_le_mul_right d (frontSize S m le)
  let B := fun x => (univ \ G.neighborFinset x) ∪ R x
  have flip (x y) (h : x ∈ B y) : y ∈ B x := by
    simp only [B,mem_union,mem_sdiff,mem_univ,true_and,mem_neighborFinset] at h ⊢
    exact h.imp (fun a z => a z.symm) (sym _ _)
  have bd (x) : (B x).card ≤ n/10+r := by
    apply (card_union_le _ _).trans (Nat.add_le_add _ (bc x))
    have z := (abs_le.mp (reg x)).1
    have u : (9:ℝ)*n ≤ 10*G.degree x := by
      have h : 0 ≤ 1/10-p+3/2*η-η^2 := by nlinarith
      linarith [mul_nonneg h (Nat.cast_nonneg (α := ℝ) n)]
    have v : 9*n ≤ 10*G.degree x := by exact_mod_cast u
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_neighborFinset_eq_degree]
    omega
  obtain ⟨t,tp,td,big⟩ := threshold d hd hn
  obtain ⟨C,hC,dis,loads⟩ := pack (d := d) T (front S n m) (by
    intro i hi
    obtain ⟨h,z⟩ := mem_filter.mp hi
    exact ⟨(data i h).1,(data i h).2,le i h,by omega⟩) B flip (n/10+r) bd (by omega)
    sz t tp td big
  refine ⟨C,?_,dis,fun x => (loads x).trans count,?_⟩
  · intro i hi
    refine ⟨(hC i hi).1,?_,fun x y e w => (hC i hi).2 x y e (mem_union_right _ w)⟩
    intro x y e
    by_contra bad
    exact (hC i hi).2 x y e (mem_union_left _ (mem_sdiff.mpr
      ⟨mem_univ _,by simpa [adj_comm] using bad⟩))
  intro i hi no
  have : ¬ n-m < i := fun z => no (mem_filter.mpr ⟨hi,z⟩)
  omega
end
end StarEarly
namespace StarRoom
open Finset
open scoped Classical
noncomputable section
variable {n k : ℕ}
def virtuals (I : Finset ℕ) (h : ℕ → ℕ) :=
  I.biUnion fun i => ({i} : Finset ℕ) ×ˢ range (h i+2)
end
end StarRoom
namespace StarRates
open Finset Real StarSurvival StarRun StarLocal StarPrefix
open scoped Classical
noncomputable section
variable {S H : Type} {W : S → Finset H} {s : S}
def riskRate (A L m b : ℝ) := 8*b + 4*(2*A^2+1)*(L/m)^2
def costRate (D : ℝ) (l : ℕ) (F : ℝ) := 2*((l-1 : ℕ) : ℝ)/D + F
theorem localRisk (z : Move W s) (A b : ℝ)
    (half : 2*(z.L : ℝ) ≤ size (W s))
    (atom : z.w.r ≤ A / size (W s))
    (small : StarEdge.pairs z.L * z.w.r ≤ 1/2)
    (bill : z.w.bill z.o z.B ≤ b) (bp : 0 ≤ b) :
    overhead z ≤ riskRate A z.L (size (W s)) b := by
  let m := size (W s)
  let l := (z.L : ℝ)
  have rp : 0 < z.w.r := one_div_pos.mpr (mul_pos z.w.db z.w.pos)
  have sq : l^2*z.w.r^2 ≤ A^2*(l/m)^2 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp.le atom 2) (sq_nonneg l)).trans ?_
    exact le_of_eq (by unfold m; ring)
  have qr : l^2*z.w.r^2/(1-StarEdge.pairs z.L*z.w.r) ≤ 2*A^2*(l/m)^2 := by
    apply (div_le_iff₀ (by linarith : 0 < 1-StarEdge.pairs z.L*z.w.r)).mpr
    nlinarith [mul_le_mul_of_nonneg_left small (show 0 ≤ A^2*(l/m)^2 by positivity)]
  let d := 2*b + (2*A^2+1)*(l/m)^2
  have dd : 0 ≤ d := by unfold d; positivity
  have hd : risk z ≤ d := by
    unfold risk d
    apply add_le_add (by linarith)
    apply max_le
    · change l^2*z.w.r^2/(1-StarEdge.pairs z.L*z.w.r) ≤ _
      linarith [sq_nonneg (l/m)]
    · change (l*(1/m))^2 ≤ _
      rw [show l*(1/m) = l/m by ring]
      nlinarith [show 0 ≤ A^2*(l/m)^2 by positivity,show l*(1/m) = l/m by ring]
  refine (overheadBound z half d hd dd).trans ?_
  exact le_of_eq (by unfold d riskRate m l; ring)
theorem localCost (z : Turn W s) (D F : ℝ) (dp : 0 < D) (low : D ≤ z.m.w.D)
    (feeCap : fee z.m.w z.m.o * size (W s)^2 ≤ F) (fp : 0 ≤ F) :
    z.toll ≤ costRate D z.m.L F := by
  rw [tollFormula]
  unfold costRate
  exact max_le (by positivity) (add_le_add (div_le_div_of_nonneg_left (by positivity) dp low) feeCap)
end
end StarRates
namespace StarClock
open Finset StarState StarHost StarRun StarLocal StarSurvival StarRates StarPrefix StarWalk StarStop
open scoped Classical
noncomputable section
variable {H : Type} {k : ℕ}
structure Book (H : Type) (k : ℕ) where
  J : H → Finset H
  start : State k H
  zero : start.1.val = 0
  len : ℕ
  fit : len ≤ k
  past : ℕ → Finset (Fin k)
  empty : past 0 = ∅
  L : ℕ → ℕ
  b : ∀ j, Fin (L j) ↪ Fin k
  ord : ∀ j, Window.Order (L j)
  parent : ℕ → Option (Fin k)
  active : ∀ j < len, 0 < L j
  fresh : ∀ j < len, Disjoint (past j) (univ.image (b j))
  next : ∀ j < len, past (j+1) = past j ∪ univ.image (b j)
  ext : ∀ j < len, ∀ x, parent j = some x → x ∈ past j
  room : (past len).card < (pool start).card
  E : ℕ → Fin k → Fin k → Prop
  init : ∀ x y, ¬ E 0 x y
  cover : ∀ j < len, ∀ x y, E (j+1) x y →
    E j x y ∨ (∃ i l : Fin (L j), 0 < i.val ∧ (ord j).par i = l.val ∧
       x = b j l ∧ y = b j i) ∨
       (∃ i : Fin (L j), i.val = 0 ∧ parent j = some x ∧ y = b j i)
  ends : ∀ j ≤ len, ∀ x y, E j x y → x ∈ past j ∧ y ∈ past j
namespace Book
variable (p : Book H k)
def Valid (j : ℕ) (s : State k H) :=
  s.1.val = j ∧ Set.InjOn s.2.2 ↑(p.past j) ∧
  (∀ x ∈ p.past j, s.2.2 x ∉ pool s) ∧
  (pool s).card + (p.past j).card = (pool p.start).card ∧
  (pool s ⊆ pool p.start) ∧ (∀ x ∈ p.past j, s.2.2 x ∈ pool p.start) ∧
  ∀ x y, p.E j x y → s.2.2 y ∈ p.J (s.2.2 x)
theorem initial : p.Valid 0 p.start := by
  refine ⟨p.zero,?_,?_,?_,Subset.rfl,?_,fun x y e => (p.init x y e).elim⟩ <;> simp [p.empty]
theorem add (j : ℕ) (h : j < p.len) :
    (p.past (j+1)).card = (p.past j).card + p.L j := by
  rw [p.next j h,card_union_of_disjoint (p.fresh j h),
    card_image_of_injective _ (p.b j).injective,card_univ,Fintype.card_fin]
theorem monotone (i j : ℕ) (le : i ≤ j) (h : j ≤ p.len) :
    (p.past i).card ≤ (p.past j).card := by
  induction j, le using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [p.add j h]
    exact (ih (by omega)).trans (Nat.le_add_right _ _)
theorem spare {j : ℕ} {s : State k H} (hj : j < p.len) (v : p.Valid j s) :
    (p.L j : ℝ) < size (pool s) := by
  have z := (p.monotone (j+1) p.len hj le_rfl).trans_lt p.room
  rw [p.add j hj] at z
  have eq := v.2.2.2.1
  simp only [size,Fintype.card_coe]
  exact_mod_cast (show p.L j < (pool s).card by omega)
structure Cell (j : ℕ) (s : State k H) where
  w : Window (pool s)
  host : w.N = nearGraph (pool s) p.J
  root : pool s
  ok : ∀ x, w.β * size (pool s) ≤ ((part (pool s) (p.J x)).card : ℝ)
  dp : 0 < w.D
  small : StarEdge.pairs (p.L j) * w.r < 1
variable {p} {j : ℕ} {s : State k H}
def turn (hj : j < p.len) (v : p.Valid j s) (a : p.Cell j s) : Turn pool s :=
  ⟨make s (v.1.trans_lt (hj.trans_le p.fit)) (p.b j) (p.ord j) p.J a.w (p.parent j)
    a.root a.ok a.small (p.spare hj v),p.active j hj,a.dp⟩
end Book
end
end StarClock
namespace StarClock
open Finset StarState StarHost StarRun StarLocal StarSurvival StarRates StarPrefix StarWalk StarStop
open scoped Classical
noncomputable section
variable {H : Type} {k : ℕ}
structure Bounds where
  A : ℝ
  D : ℝ
  B : ℕ → ℝ
  F : ℕ → ℝ
  dp : 0 < D
  bp : ∀ j, 0 ≤ B j
  fp : ∀ j, 0 ≤ F j
namespace Book
variable (p : Book H k) (r : Bounds)
def left (j : ℕ) := ((pool p.start).card : ℝ) - (p.past j).card
def risk (j : ℕ) := riskRate r.A (p.L j) (p.left j) (r.B j)
def cost (j : ℕ) := costRate r.D (p.L j) (r.F j)
def Ready (j : ℕ) (s : State k H) (hj : j < p.len) (v : p.Valid j s) (a : p.Cell j s) :=
  2*(p.L j : ℝ) ≤ size (pool s) ∧ a.w.r ≤ r.A / size (pool s) ∧
  StarEdge.pairs (p.L j) * a.w.r ≤ 1/2 ∧
  a.w.bill (p.ord j) (turn hj v a).m.B ≤ r.B j ∧
  r.D ≤ a.w.D ∧ fee a.w (p.ord j) * size (pool s)^2 ≤ r.F j
def Enabled (j : ℕ) (s : State k H) :=
  ∃ (hj : j < p.len) (v : p.Valid j s) (a : p.Cell j s), p.Ready r j s hj v a
def runOne (j : ℕ) (s : State k H) : Option (Turn pool s) :=
  if h : p.Enabled r j s then
    some (turn h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose)
  else none
theorem opens {j : ℕ} {s : State k H} {t : Turn pool s}
    (e : p.runOne r j s = some t) :
    ∃ (hj : j < p.len) (v : p.Valid j s) (a : p.Cell j s),
      p.Ready r j s hj v a ∧ t = turn hj v a := by
  unfold runOne at e
  split at e
  · rename_i h
    exact ⟨_,_,_,h.choose_spec.choose_spec.choose_spec,(Option.some.inj e).symm⟩
  contradiction
theorem amount {j : ℕ} {s : State k H} (v : p.Valid j s) :
    p.left j = size (pool s) := by
  simp only [size,Fintype.card_coe,left]
  apply sub_eq_of_eq_add
  exact_mod_cast v.2.2.2.1.symm
def schedule [Fintype H] : Schedule (State k H) H where
  W := pool
  start := p.start
  turn := p.runOne r
  clock := fun s => min s.1.val p.len
  len := p.len
  r := p.risk r
  c := p.cost r
  rp := by
    intro j
    have := r.bp j
    unfold risk riskRate
    positivity
  cp := by
    intro j
    have := r.fp j
    have := r.dp
    unfold cost costRate
    positivity
  zero := by simp [p.zero]
  endAt := fun _ => min_le_right _ _
  progress := by
    intro j s t e u hu
    obtain ⟨hj,v,a,_,rfl⟩ := p.opens r e
    obtain ⟨z,_,rfl⟩ := preimage _ _ _ hu
    change min (s.1.val+1) p.len = min s.1.val p.len + 1
    rw [v.1]; omega
  riskCap := by
    intro j s t e
    obtain ⟨hj,v,a,⟨h,b,c,d,_⟩,rfl⟩ := p.opens r e
    rw [v.1,min_eq_left hj.le,risk,p.amount v]
    exact localRisk (turn hj v a).m r.A (r.B j) h b c d (r.bp j)
  costCap := by
    intro j s t e
    obtain ⟨hj,v,a,⟨_,_,_,_,low,feeCap⟩,rfl⟩ := p.opens r e
    rw [v.1,min_eq_left hj.le]
    exact localCost (turn hj v a) r.D (r.F j) r.dp low feeCap (r.fp j)
variable [Fintype H]
def Reach (j : ℕ) (s : State k H) :=
  ∃ g, 0 < ((p.schedule r).plan.paths j).p (s,g)
end Book
end
end StarClock
namespace StarMargin
open StarSurvival StarStop Real Finset
open scoped Classical
noncomputable section
variable {U S H : Type} [Fintype U] [Fintype S] [Fintype H] [Nonempty H]
    [Fintype (Equiv.Perm H)] {b : ℕ}
    (P : ℕ → U → Serial S H b) (A : ∀ j s, Serial.Charges (P j s))
    (F : ℕ → U → Z S H (Fin b) → U) (s₀ : U) (V : H → U → ℝ)
end
end StarMargin
namespace StarMargin
open Finset StarEarly SimpleGraph
open scoped Classical
noncomputable section
variable {n d : ℕ}
def loss (R : Fin n → Finset (Fin n)) (S : Finset ℕ)
    (C : ℕ → SimpleGraph (Fin n)) (x : Fin n) :=
  R x ∪ S.biUnion fun i => line (C i) x
def remRow (G : SimpleGraph (Fin n)) (R : Fin n → Finset (Fin n))
    (S : Finset ℕ) (C : ℕ → SimpleGraph (Fin n)) (x : Fin n) :=
  G.neighborFinset x \ loss R S C x
end
end StarMargin
namespace StarConvert
open Finset StarFive StarClock StarState
open scoped Classical
noncomputable section
variable {H : Type} {n d K l q : ℕ} {p : ℕ → ℕ} {f : ℕ → Fin n}
    (a : Calendar p d K (range l) (q+1)) (fi : Set.InjOn f ↑(range l))
theorem closed (j : ℕ) (hj : j ≤ q+1) (i : ℕ) (hi : i ∈ a.past j) (ne : i ≠ 0) :
    p i ∈ a.past j := by
  induction j with
  | zero => simp [a.start] at hi
  | succ j ih =>
    rw [a.advance j hj] at hi ⊢
    rcases mem_union.mp hi with h|h
    · exact mem_union_left _ (ih (by omega) h)
    by_cases e : i = a.root j
    · subst i; exact mem_union_left _ (((a.valid j hj).ext ne).1)
    exact mem_union_right _ (((a.valid j hj).inner i h e).1)
def block (j : ℕ) := a.block (min j q)
theorem piece (j : ℕ) : Piece p (a.past (min j q)) (block a j) (a.root (min j q)) :=
  a.valid _ (Nat.lt_succ_of_le (min_le_right _ _))
theorem sub (j : ℕ) : block a j ⊆ range l :=
  (a.enters (Nat.lt_succ_of_le (min_le_right j q))).trans (a.bound (by omega))
def label (j : ℕ) : Fin (block a j).card ↪ Fin n where
  toFun i := f (idx (block a j) i)
  inj' := by
    intro x y h
    exact Fin.ext (idx_inj _ (mem_range.mpr x.isLt) (mem_range.mpr y.isLt)
      (fi (sub a j (idx_mem _ x.isLt)) (sub a j (idx_mem _ y.isLt)) h))
theorem labels (j : ℕ) (hj : j < q+1) :
    univ.image (label a fi j) = (a.block j).image f := by
  rw [← show block a j = a.block j by simp [block,min_eq_left (show j ≤ q by omega)]]
  ext x
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨_,idx_mem _ i.isLt,rfl⟩
  intro h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact mem_image.mpr ⟨⟨_,rank_mem hi⟩,mem_univ _,congrArg f (undo hi)⟩
def realBook (J : H → Finset H) (W : Finset H) (x₀ : H)
    (fit : l ≤ n) (room : l < W.card) : Book H n where
  J := J
  start := (0,W,fun _ => x₀)
  zero := rfl
  len := q+1
  fit := a.steps.trans (by simpa using fit)
  past j := (a.past j).image f
  empty := by simp [a.start]
  L j := (block a j).card
  b := label a fi
  ord j := (piece a j).order
  parent j := if a.root j = 0 then none else some (f (p (a.root j)))
  active j _ := card_pos.mpr ⟨_,(piece a j).root⟩
  fresh := by
    intro j hj
    rw [labels a fi j hj]
    apply disjoint_left.mpr
    intro x u v
    obtain ⟨i,hi,rfl⟩ := mem_image.mp u
    obtain ⟨l,hl,e⟩ := mem_image.mp v
    have h := fi (a.bound hj (a.enters hj hl)) (a.bound hj.le hi) e
    exact disjoint_left.mp (a.valid j hj).dis hi (h ▸ hl)
  next := by
    intro j hj
    rw [labels a fi j hj,a.advance j hj,image_union]
  ext := by
    intro j hj x e
    split at e
    · contradiction
    rename_i nz
    exact mem_image.mpr ⟨_,((a.valid j hj).ext nz).1,Option.some.inj e⟩
  room := by
    change ((a.past (q+1)).image f).card < W.card
    rw [a.finish,card_image_of_injOn fi,card_range]
    exact room
  E j x y := ∃ i ∈ a.past j, i ≠ 0 ∧ f (p i) = x ∧ f i = y
  init := by simp [a.start]
  ends := by
    rintro j hj x y ⟨i,hi,nz,rfl,rfl⟩
    exact ⟨mem_image_of_mem f (closed a j hj i hi nz),mem_image_of_mem f hi⟩
  cover := by
    rintro j hj x y ⟨i,hi,nz,rfl,rfl⟩
    rw [a.advance j hj] at hi
    rcases mem_union.mp hi with old|h
    · exact .inl ⟨i,old,nz,rfl,rfl⟩
    right
    have eq : min j q = j := min_eq_left (by omega)
    have hb : i ∈ block a j := by simpa [block,eq] using h
    let z : Fin (block a j).card := ⟨_,rank_mem hb⟩
    have iz : idx (block a j) z = i := undo hb
    have y : f i = label a fi j z := congrArg f iz.symm
    by_cases zero : z.val = 0
    · have fst := (piece a j).first
      rw [eq] at fst
      have e : i = a.root j := iz.symm.trans (by rw [zero,fst])
      refine .inr ⟨z,zero,?_,y⟩
      simp [← e,nz]
    have pos := Nat.pos_of_ne_zero zero
    obtain ⟨le,pa⟩ := (piece a j).parent _ pos z.isLt
    rw [iz] at pa
    exact .inl ⟨z,⟨_,le.trans z.isLt⟩,pos,rfl,congrArg f pa.symm,y⟩
end
end StarConvert
namespace StarConvert
open Finset StarFive StarClock StarState StarSurvival StarStop
open scoped Classical
noncomputable section
variable {H : Type} [Fintype H] {n d K l q : ℕ} {p : ℕ → ℕ} {f : ℕ → Fin n}
    (a : Calendar p d K (range l) (q+1)) (fi : Set.InjOn f ↑(range l))
    (J : H → Finset H) (W : Finset H) (x₀ : H) (fit : l ≤ n) (room : l < W.card)
end
end StarConvert
namespace StarGate
open StarSurvival StarState StarLocal StarHost StarPrefix StarClock Finset Real
open scoped Classical
noncomputable section
variable {H S U : Type} [Fintype S] [Fintype H] [Fintype (Equiv.Perm H)] {b l : ℕ}
end
end StarGate
namespace StarFactor
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V]
abbrev Rows (V : Type) := V → Finset V
def Sym (J : Rows V) := ∀ x y, y ∈ J x ↔ x ∈ J y
def cut (H : Rows V) (x y z : V) :=
  (H z).filter fun w => ¬ ((z = x ∧ w = y) ∨ (z = y ∧ w = x))
def put (H : Rows V) (x y z : V) :=
  if z = x then insert y (H z) else if z = y then insert x (H z) else H z
def hit (z x : V) : ℕ := if z = x then 1 else 0
variable {H J : Rows V} {x y : V}
theorem cutSym (s : Sym H) (x y : V) : Sym (cut H x y) := by
  intro a b
  simp only [cut,mem_filter,s a b]
  tauto
theorem cutSub (H : Rows V) (x y z : V) : cut H x y z ⊆ H z := filter_subset _ _
theorem cutSize (s : Sym H) (ne : x ≠ y) (e : y ∈ H x) (z : V) :
    (cut H x y z).card + hit z x + hit z y = (H z).card := by
  by_cases a : z = x
  · subst z
    have q : cut H x y x = (H x).erase y := by ext; simp [cut,ne,and_comm]
    rw [q]; simp [hit,ne,card_erase_add_one e]
  by_cases b : z = y
  · subst z
    have q : cut H x y y = (H y).erase x := by ext; simp [cut,a,and_comm]
    rw [q]; simp [hit,a,card_erase_add_one ((s _ _).mp e)]
  simp [hit,cut,a,b]
theorem putMem (ne : x ≠ y) (a b : V) :
    b ∈ put H x y a ↔ b ∈ H a ∨ (a=x ∧ b=y) ∨ (a=y ∧ b=x) := by
  by_cases h : a=x
  · subst a; simp [put,ne,or_comm]
  by_cases k : a=y
  · subst a; simp [put,h,or_comm]
  simp [put,h,k]
theorem putSym (s : Sym H) (ne : x ≠ y) : Sym (put H x y) := by
  intro a b
  rw [putMem ne,putMem ne,s a b]; tauto
theorem putSize (s : Sym H) (ne : x ≠ y) (e : y ∉ H x) (z : V) :
    (put H x y z).card = (H z).card + hit z x + hit z y := by
  by_cases a : z = x
  · subst z; simp [put,hit,ne,e]
  by_cases b : z = y
  · subst z; simp [put,hit,a,show x ∉ H y from fun h => e ((s _ _).mpr h)]
  simp [put,hit,a,b]
structure Fits (J : Rows V) (t : ℕ) (H : Rows V) : Prop where
  symm : Sym H
  sub : ∀ z, H z ⊆ J z
  low : ∀ z, t ≤ (H z).card
variable [Fintype V] {t : ℕ}
def Best (J : Rows V) (t : ℕ) (H : Rows V) :=
  Fits J t H ∧ ∀ F, Fits J t F → ∑ z, (H z).card ≤ ∑ z, (F z).card
theorem saturated (opt : Best J t H) (ir : ∀ z, z ∉ J z)
    (hx : t < (H x).card) (e : y ∈ H x) : (H y).card = t := by
  have ne : x ≠ y := fun eq => ir x (opt.1.sub _ (eq ▸ e))
  have q := cutSize opt.1.symm ne e
  by_contra no
  have hy := opt.1.low y
  have f : Fits J t (cut H x y) := by
    refine ⟨cutSym opt.1.symm _ _,fun z => (cutSub _ _ _ _).trans (opt.1.sub z),?_⟩
    intro z
    have hz := q z
    have := opt.1.low z
    unfold hit at hz
    split_ifs at hz <;> grind
  refine (opt.2 _ f).not_gt (sum_lt_sum (fun z _ => card_le_card (cutSub _ _ _ _)) ?_)
  exact ⟨x,mem_univ _,by have := q x; simp [hit,ne] at this; omega⟩
theorem exchange (opt : Best J t H) (sj : Sym J) (ir : ∀ z, z ∉ J z)
    (hx : t < (H x).card) (hy : t < (H y).card)
    (twice : x = y → t+2 ≤ (H x).card)
    {u v : V} (a : u ∈ H x) (b : v ∈ H y)
    (uy : u ≠ y) (e : v ∈ J u) (miss : v ∉ H u) : False := by
  have xu : x ≠ u := fun w => ir x (opt.1.sub _ (w ▸ a))
  have yv : y ≠ v := fun w => ir y (opt.1.sub _ (w ▸ b))
  have uv : u ≠ v := fun w => ir u (w ▸ e)
  let A := cut H x u
  let B := cut A y v
  let F := put B u v
  have bv : v ∈ A y := mem_filter.mpr ⟨b,by simp [uv.symm,uy.symm]⟩
  have sa : Sym A := cutSym opt.1.symm _ _
  have sb : Sym B := cutSym sa _ _
  have bh (z) : B z ⊆ H z := (cutSub _ _ _ _).trans (cutSub _ _ _ _)
  have eq (z) : (F z).card + hit z x + hit z y = (H z).card := by
    have d : (B z).card + hit z y + hit z v = (A z).card := cutSize sa yv bv z
    have c : (A z).card + hit z x + hit z u = (H z).card := cutSize opt.1.symm xu a z
    have f : (F z).card = (B z).card + hit z u + hit z v :=
      putSize sb uv (fun h => miss (bh u h)) z
    omega
  have good : Fits J t F := by
    refine ⟨putSym sb uv,?_,?_⟩
    · intro z w h
      rcases (putMem uv z w).mp h with r|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact opt.1.sub z (bh z r)
      · exact e
      exact (sj _ _).mp e
    intro z
    have hz := eq z
    have := opt.1.low z
    unfold hit at hz
    split_ifs at hz <;> grind
  refine (opt.2 _ good).not_gt (sum_lt_sum (fun z _ => by have := eq z; omega) ?_)
  exact ⟨x,mem_univ _,by have := eq x; simp [hit] at this; omega⟩
end
end StarFactor
namespace StarFactor
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {J H : Rows V} {t : ℕ}
theorem cross (F : Rows V) (sym : Sym F) (A B : Finset V)
    (avoid : ∀ u ∈ A, ∀ v ∈ B, v ∉ F u) :
    ∑ u ∈ A, (F u).card ≤ ∑ v ∈ Bᶜ, (F v).card := by
  calc
    _ = ∑ u ∈ A, ∑ v ∈ Bᶜ, if u ∈ F v then 1 else 0 := by
      refine sum_congr rfl fun u hu => ?_
      have e : Bᶜ.filter (fun v => u ∈ F v) = F u := by
        ext v
        rw [mem_filter,mem_compl,sym v u]
        exact ⟨And.right,fun h => ⟨fun a => avoid u hu v a h,h⟩⟩
      rw [← sum_filter,e];simp
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro v _
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      exact card_le_card (fun _ h => (mem_filter.mp h).2)
theorem handshake (s : Sym H) (ir : ∀ x, x ∉ H x) :
    ∃ k, ∑ x, (H x).card = 2*k := by
  let G : SimpleGraph V := ⟨fun x y => y ∈ H x,⟨fun x y => (s x y).mp⟩,⟨ir⟩⟩
  refine ⟨G.edgeFinset.card,?_⟩
  rw [← G.sum_degrees_eq_twice_card_edges]
  apply sum_congr rfl
  intro x _
  rw [← G.card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp [G]
theorem deficits (opt : Best J t H) (ir : ∀ z, z ∉ J z)
    (par : Even (Fintype.card V * t)) (x : V) (hx : t < (H x).card) :
    ∃ y, t < (H y).card ∧ (x = y → t+2 ≤ (H x).card) := by
  by_cases h : ∃ y, t < (H y).card ∧ x ≠ y
  · obtain ⟨y,hy,ne⟩ := h
    exact ⟨y,hy,fun e => (ne e).elim⟩
  refine ⟨x,hx,fun _ => ?_⟩
  have e : ∑ z, (H z).card = ∑ z, (t + if z=x then (H x).card-t else 0) := by
    apply sum_congr rfl
    intro z _
    by_cases w : z=x
    · subst z;simp;omega
    have q := opt.1.low z
    have u : ¬ t < (H z).card := fun a => h ⟨z,a,Ne.symm w⟩
    simp [w];omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ] at e
  simp only [sum_ite_eq',mem_univ,if_true] at e
  obtain ⟨k,hk⟩ := handshake opt.1.symm (fun z w => ir z (opt.1.sub z w))
  obtain ⟨l,hl⟩ := par
  omega
theorem regular (J : Rows V) (sym : Sym J) (ir : ∀ z, z ∉ J z)
    (t : ℕ) (par : Even (Fintype.card V * t))
    (a b : ℕ) (low : ∀ z, t+a ≤ (J z).card) (up : ∀ z, (J z).card ≤ t+b)
    (room : b*(Fintype.card V-t) < a*t) :
    ∃ H : Rows V, Sym H ∧ (∀ z, H z ⊆ J z) ∧ ∀ z, (H z).card = t := by
  let Ω := univ.filter (Fits J t)
  have mem : J ∈ Ω := mem_filter.mpr ⟨mem_univ _,sym,fun _ => Subset.rfl,
    fun z => (Nat.le_add_right _ _).trans (low z)⟩
  obtain ⟨H,hH,ho⟩ := exists_min_image Ω (fun H => ∑ z, (H z).card) ⟨J,mem⟩
  have opt : Best J t H := ⟨(mem_filter.mp hH).2,fun F h => ho _ (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  refine ⟨H,opt.1.symm,opt.1.sub,fun x => ?_⟩
  by_contra ne
  have hx := lt_of_le_of_ne (opt.1.low x) (Ne.symm ne)
  obtain ⟨y,hy,twice⟩ := deficits opt ir par x hx
  let F := fun z => J z \ H z
  have sf : Sym F := by
    intro i j
    simp only [F,mem_sdiff,sym i j,opt.1.symm i j]
  have avoid (u) (hu : u ∈ H x) (v) (hv : v ∈ H y) : v ∉ F u := by
    have uy : u ≠ y := by
      intro e;subst u;exact hy.ne' (saturated opt ir hx hu)
    intro h
    exact exchange opt sym ir hx hy twice hu hv uy (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
  apply room.not_ge
  calc
    a*t ≤ a*(H x).card := Nat.mul_le_mul_left _ hx.le
    _ ≤ ∑ u ∈ H x, (F u).card := by
      rw [Nat.mul_comm,← smul_eq_mul,← sum_const]
      apply sum_le_sum
      intro u hu
      unfold F
      rw [card_sdiff_of_subset (opt.1.sub _),saturated opt ir hx hu]
      have := low u
      omega
    _ ≤ ∑ v ∈ (H y)ᶜ, (F v).card := cross F sf _ _ avoid
    _ ≤ ∑ _v ∈ (H y)ᶜ, b := by
      apply sum_le_sum
      intro v _
      unfold F
      rw [card_sdiff_of_subset (opt.1.sub _)]
      have := up v
      have := opt.1.low v
      omega
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,card_compl,Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hy.le _)
end
end StarFactor
namespace StarInitial
open Finset StarFactor StarEarly StarMargin
open scoped Classical
noncomputable section
variable {n d : ℕ}
def target (n : ℕ) (η p : ℝ) := 2*⌊(1-p+η)*n/2⌋₊
theorem arithmetic (n : ℕ) (η p : ℝ) (ep : 0 < η) (eu : η ≤ 1/1000) (pu : p ≤ 1/10)
    (big : 100 ≤ η*n) :
    let t := target n η p
    let a := ⌊η*n/3⌋₊
    Even (n*t) ∧ 9*n ≤ 10*t ∧ (3*a)*(n-t) < a*t ∧
    (t : ℝ) ≤ (1-p+η)*n ∧ (1-p+η)*n < t+2 ∧
    (∀ g h : ℕ, h ≤ g → (g:ℝ)-h ≤ η*n/8 →
      |(g:ℝ)-(1-p+3/2*η)*n| ≤ η^2*n →
      t+a ≤ h ∧ h ≤ t+3*a ∧ (g:ℝ)-t ≤ η*n) := by
  intro t a
  have nn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have np : 0 < (n:ℝ) := by by_contra! h; nlinarith
  have pu' := mul_le_mul_of_nonneg_right pu nn
  have pos : 0 ≤ (1-p+η)*n/2 := by linarith
  have tu : (t:ℝ) ≤ (1-p+η)*n := by
    unfold t target;push_cast;linarith [Nat.floor_le pos]
  have tl : (1-p+η)*n < (t:ℝ)+2 := by
    unfold t target;push_cast;linarith [Nat.lt_floor_add_one ((1-p+η)*n/2)]
  have au : (a:ℝ) ≤ η*n/3 := Nat.floor_le (by positivity)
  have al : η*n/3 < (a:ℝ)+1 := Nat.lt_floor_add_one _
  have h : 9*n ≤ 10*t := by exact_mod_cast (show 9*(n:ℝ) ≤ 10*t by linarith)
  have hp : 0 < n := by exact_mod_cast np
  have ap : 0 < a := by exact_mod_cast (show 0 < (a:ℝ) by linarith)
  refine ⟨⟨n*⌊(1-p+η)*n/2⌋₊,by unfold t target;ring⟩,h,?_,tu,tl,?_⟩
  · rw [mul_comm 3 a,mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by omega) ap
  intro g l le w reg
  have lg : (l:ℝ) ≤ g := by exact_mod_cast le
  obtain ⟨lo,hi⟩ := abs_le.mp reg
  have err := mul_le_mul_of_nonneg_right (show η^2 ≤ η/1000 by nlinarith) nn
  refine ⟨?_,?_,by linarith⟩
  · exact_mod_cast (show (t:ℝ)+a ≤ l by linarith)
  · exact_mod_cast (show (l:ℝ) ≤ t+3*a by linarith)
theorem make (G : SimpleGraph (Fin n)) (J : Rows (Fin n)) (sym : Sym J)
    (ir : ∀ x, x ∉ J x) (η p : ℝ) (ep : 0 < η) (eu : η ≤ 1/1000)
    (pu : p ≤ 1/10) (big : 100 ≤ η*n)
    (reg : ∀ x, |(G.degree x : ℝ) - (1-p+3/2*η)*n| ≤ η^2*n)
    (loss : ∀ x, (J x).card ≤ G.degree x ∧ (G.degree x:ℝ)-(J x).card ≤ η*n/8) :
    ∃ H : Rows (Fin n), Sym H ∧ (∀ x, H x ⊆ J x) ∧
    (∀ x, (H x).card = target n η p) ∧ (∀ x, (G.degree x:ℝ)-(H x).card ≤ η*n) ∧
    ∀ x y, 4/5 ≤ ((H x ∩ H y).card:ℝ)/n := by
  obtain ⟨par,h,room,_,_,cap⟩ := arithmetic n η p ep eu pu big
  have w (x) := cap (G.degree x) (J x).card (loss x).1 (loss x).2 (reg x)
  obtain ⟨H,s,sub,eq⟩ := regular J sym ir (target n η p) (by simpa using par)
    ⌊η*n/3⌋₊ (3*⌊η*n/3⌋₊) (fun x => (w x).1) (fun x => (w x).2.1) (by simpa using room)
  refine ⟨H,s,sub,eq,fun x => by rw [eq];exact (w x).2.2,?_⟩
  intro x y
  have c := card_union_add_card_inter (H x) (H y)
  rw [eq,eq] at c
  have l : (H x ∪ H y).card ≤ n := by simpa using card_le_univ (H x ∪ H y)
  have z : (4:ℝ)*n ≤ 5*(H x ∩ H y).card := by
    exact_mod_cast (show 4*n ≤ 5*(H x ∩ H y).card by omega)
  have np : 0 < (n:ℝ) := by by_contra! u; nlinarith
  rw [le_div_iff₀ np];linarith
end
end StarInitial
namespace StarInitial
open Finset StarFactor StarEarly StarMargin
open scoped Classical
noncomputable section
variable {n d : ℕ}
end
end StarInitial
namespace StarKernel
open Finset StarWalk StarLocal
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] (w : Window V)
def base := size V / vol w.N
def err (x : V) := 1 - ((w.N x).card:ℝ) * base w
def bridge (x y z : V) : ℝ :=
  if z ∈ w.N x ∩ w.N y then 1 / ((w.N x ∩ w.N y).card:ℝ) else 0
def shift (x z : V) := ∑ y, (err w x - err w y) / size V * bridge w x y z
def weight (x z : V) := (if z ∈ w.N x then base w else 0) + shift w x z + shift w z x
theorem sumErr : ∑ x, err w x = 0 := by
  simp only [err,sum_sub_distrib,← sum_mul,sum_const,nsmul_eq_mul,card_univ,mul_one]
  change size V - vol w.N * (size V / vol w.N) = 0
  have h := w.vpos
  field_simp
  ring
theorem errBound (x : V) : |err w x| ≤ 2*w.θ/w.β := by
  have m := w.pos
  have b := w.db
  have v := w.vpos
  rw [show err w x = -(w.π.p x - 1 / size V) * size V by
    change 1 - ((w.N x).card:ℝ) * (size V / vol w.N) =
      -(((w.N x).card:ℝ)/vol w.N - 1/size V) * size V
    field_simp;ring,abs_mul,abs_neg,abs_of_pos m]
  refine (mul_le_mul_of_nonneg_right (w.flat x) m.le).trans_eq ?_
  unfold Window.r
  field_simp
theorem massBridge (hk : 0 < w.k) (x y : V) : ∑ z, bridge w x y z = 1 := by
  have hc : 0 < ((w.N x ∩ w.N y).card:ℝ) := by exact_mod_cast hk.trans_le (w.co x y)
  unfold bridge
  rw [← sum_filter,show univ.filter (fun z => z ∈ w.N x ∩ w.N y) = w.N x ∩ w.N y by ext;simp,
    sum_const,nsmul_eq_mul]
  field_simp
theorem row (hk : 0 < w.k) (x : V) : ∑ z, shift w x z = err w x := by
  unfold shift
  rw [sum_comm]
  simp only [← mul_sum,massBridge w hk,mul_one,div_eq_mul_inv,← sum_mul,sum_sub_distrib,
    sumErr,sum_const,card_univ,nsmul_eq_mul,sub_zero]
  have h := w.pos
  change size V * err w x * (size V)⁻¹ = _
  field_simp
theorem column (z : V) : ∑ x, shift w x z = 0 := by
  suffices e : ∑ x, shift w x z = -∑ x, shift w x z by linarith
  unfold shift
  conv => lhs; rw [sum_comm]
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun y _ => ?_
  have bc : bridge w y x z = bridge w x y z := by simp [bridge, inter_comm]
  rw [bc]; ring
theorem total (hk : 0 < w.k) (x : V) : ∑ z, weight w x z = 1 := by
  unfold weight
  rw [sum_add_distrib,sum_add_distrib,row w hk,column,← sum_filter,
    show univ.filter (fun z => z ∈ w.N x) = w.N x by ext;simp,sum_const,nsmul_eq_mul]
  unfold err
  ring
theorem symmetric (x y : V) : weight w x y = weight w y x := by
  simp only [weight,w.sym x y]
  ring
theorem off (x y : V) (h : y ∉ w.N x) : weight w x y = 0 := by
  have aux (a b : V) (e : b ∉ w.N a) : shift w a b = 0 := by simp [shift,bridge,e]
  rw [weight,if_neg h,aux x y h,aux y x (mt (w.sym x y).mpr h)]
  ring
theorem shiftBound (hk : 0 < w.k) (ε : ℝ) (he : ∀ x, |err w x| ≤ ε) (x z : V) :
    |shift w x z| ≤ 2*ε/w.k := by
  have m := w.pos
  have k : 0 < (w.k:ℝ) := by exact_mod_cast hk
  have e := (abs_nonneg _).trans (he x)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _y : V, 2*ε/size V*(1/w.k) := by
      refine sum_le_sum fun y _ => ?_
      rw [abs_mul,abs_div,abs_of_pos m]
      refine mul_le_mul (div_le_div_of_nonneg_right ((abs_sub _ _).trans
        (by linarith [he x,he y])) m.le) ?_ (abs_nonneg _) (by positivity)
      unfold bridge
      split
      · rw [abs_of_nonneg (by positivity)]
        exact one_div_le_one_div_of_le k (by exact_mod_cast w.co x y)
      · rw [abs_zero];positivity
    _ = _ := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      change size V * _ = _
      field_simp
theorem price (hk : 0 < w.k) (ε : ℝ) (he : ∀ x, |err w x| ≤ ε) (x y : V) (h : y ∈ w.N x) :
    |weight w x y - base w| ≤ 4*ε/w.k := by
  rw [weight,if_pos h,show base w + shift w x y + shift w y x - base w =
    shift w x y + shift w y x by ring]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (shiftBound w hk ε he x y) (shiftBound w hk ε he y x)).trans_eq ?_
  ring
end
end StarKernel
namespace StarKernel
open Finset StarWalk StarLocal StarStop
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {L : ℕ} (w : Window V)
def U : Law V where
  p _ := 1/size V
  pos _ := (one_div_pos.mpr w.pos).le
  total := by
    rw [sum_const,nsmul_eq_mul,card_univ]
    change size V * (1 / size V) = 1
    have m := w.pos
    field_simp
def toll := 4*(2*w.θ/w.β)/w.k
structure Plan (w : Window V) : Prop where
  hk : 0 < w.k
  slack : toll w < base w
namespace Plan
variable {w} (a : Plan w)
def low (_ : Plan w) := base w - toll w
def r (_ : Plan w) := max w.r (base w + toll w)
def δ := (w.k:ℝ)*(a.low*a.low)*size V
theorem lp : 0 < a.low := sub_pos.mpr a.slack
theorem rp : 0 < a.r := (one_div_pos.mpr (mul_pos w.db w.pos)).trans_le (le_max_left _ _)
theorem interval (x y : V) (e : y ∈ w.N x) : a.low ≤ weight w x y ∧ weight w x y ≤ a.r := by
  have z : |weight w x y - base w| ≤ toll w := price w a.hk _ (errBound w) x y e
  refine ⟨by unfold low; linarith [(abs_le.mp z).1],le_trans ?_ (le_max_right _ _)⟩
  linarith [(abs_le.mp z).2]
def P (x : V) : Law V where
  p := weight w x
  pos y := by
    by_cases h : y ∈ w.N x
    · exact a.lp.le.trans (a.interval x y h).1
    rw [off w x y h]
  total := total w a.hk x
theorem capP (x y : V) : (a.P x).p y ≤ a.r := by
  by_cases h : y ∈ w.N x
  · exact (a.interval x y h).2
  change weight w x y ≤ _
  rw [off w x y h]
  exact a.rp.le
theorem columns (y : V) : ∑ x, (a.P x).p y = 1 := by
  exact (sum_congr rfl fun x _ => symmetric w x y).trans (total w a.hk y)
theorem stat (y : V) : mean (U w) (fun x => (a.P x).p y) = (U w).p y := by
  simp only [mean,U,← mul_sum,a.columns,mul_one]
theorem common (x y : V) :
    ∃ B : Finset V, w.k ≤ B.card ∧ ∀ z ∈ B, a.low ≤ (a.P x).p z ∧ a.low ≤ (a.P z).p y := by
  refine ⟨_,w.co x y,fun z hz => ?_⟩
  exact ⟨(a.interval _ _ (mem_inter.mp hz).1).1,
    (a.interval _ _ ((w.sym y z).mp (mem_inter.mp hz).2)).1⟩
theorem minor (x : V) : a.δ * (U w).p x ≤ w.k*(a.low*a.low) := by
  have m := w.pos
  simp only [δ,U]
  field_simp
  exact le_rfl
variable (o : Window.Order L) (v : V) (ρ : Law V)
def raw := paths v (kernel (L := L) v o.par ρ a.P) L
def rel (B : ℝ) (i : ℕ) := (1-a.δ)^(o.depth i / 2) * B
theorem decay (B : ℝ) (rootNear : ∀ x, |ρ.p x - (U w).p x| ≤ B*(U w).p x)
    (i : ℕ) (hi : i < L) (y : V) :
    |(marginal v (a.raw o v ρ) i).p y - (U w).p y| ≤ a.rel o B i * (U w).p y := by
  have st := a.stat
  induction i using Nat.strong_induction_on generalizing y with
  | h i ih =>
    by_cases h0 : i = 0
    · subst i
      unfold raw
      rw [root v o.par ρ a.P hi,rel,o.zero]
      simpa using rootNear y
    have h := o.prior i (by omega) hi
    have d := o.inc i (by omega) hi
    by_cases hp : o.par i = 0
    · have z : a.rel o B i = B := by simp [rel,d,hp,o.zero]
      rw [z]
      unfold raw
      rw [propagation v o.par ρ a.P i hi h y]
      have c := StarWalk.column (marginal v (a.raw o v ρ) (o.par i)) (U w)
        (fun x => (a.P x).p y) ((U w).p y) 0 B (st y)
        (fun x => by simpa using (a.P x).pos y) (by
          intro x
          simpa only [hp,rel,o.zero,Nat.zero_div,pow_zero,one_mul] using ih _ h (h.trans hi) x)
      simpa only [sub_zero,one_mul,raw] using c
    have g := o.prior (o.par i) (by omega) (h.trans hi)
    have dd : o.depth i / 2 = o.depth (o.par (o.par i)) / 2 + 1 := by
      rw [d,o.inc _ (by omega) (h.trans hi)]; omega
    have eq : a.rel o B i = (1-a.δ)*a.rel o B (o.par (o.par i)) := by
      unfold rel; rw [dd,pow_succ]; ring
    rw [eq]
    exact grandchild v o.par ρ (U w) a.P i hi h g w.k a.low a.δ _
      a.lp.le a.common st a.minor
      (ih _ (g.trans h) (g.trans (h.trans hi))) y
theorem seed (rc : ∀ x, ρ.p x ≤ a.r) (x : V) :
    |ρ.p x - (U w).p x| ≤ (a.r*size V)*(U w).p x := by
  have m := w.pos
  have u : 1/size V ≤ a.r := by
    have h : w.β*size V ≤ size V := (w.deg x).trans (by exact_mod_cast card_le_univ _)
    exact (one_div_le_one_div_of_le (mul_pos w.db m) h).trans (le_max_left _ _)
  simp only [U, mul_one_div,mul_div_cancel_right₀ _ m.ne']
  rw [abs_le]
  constructor <;> linarith [ρ.pos x,rc x,one_div_pos.mpr m]
def atom (B : ℝ) (i : ℕ) := a.rel o B i * (1/size V)
theorem limit (rootCap : ∀ x, ρ.p x ≤ a.r) :
    StarEdge.Cap (a.raw o v ρ).p (read v) L a.r := by
  apply StarWalk.cap
  intro i _ x y
  by_cases e : i = 0
  · simpa [kernel,e] using rootCap y
  simp only [kernel,if_neg e]
  exact a.capP _ _
variable (rootCap : ∀ x, ρ.p x ≤ a.r) (small : StarEdge.pairs L * a.r < 1)
def sample (rootCap : ∀ x, ρ.p x ≤ a.r) (small : StarEdge.pairs L * a.r < 1) :=
  reject (a.raw o v ρ) (StarEdge.clash (read v) L)
    (feasible _ v a.r a.rp.le
      (a.limit o v ρ rootCap) small)
include rootCap small
theorem support (tape : Tape L V) (ha : 0 < (a.sample o v ρ rootCap small).p tape) :
    Function.Injective tape ∧
    (∀ h : 0 < L, 0 < ρ.p (tape ⟨0,h⟩)) ∧
    ∀ i < L, 0 < i → read v i tape ∈ w.N (read v (o.par i) tape) := by
  have good : ¬StarEdge.clash (read v) L tape := by
    by_contra h
    simp [sample,reject,h] at ha
  have pos : 0 < (a.raw o v ρ).p tape := by
    by_contra! h
    have eq := le_antisymm h ((a.raw o v ρ).pos _)
    simp [sample,reject,eq] at ha
  refine ⟨distinct v tape good,?_,?_⟩
  · intro h
    have z : 0 < (marginal v (a.raw o v ρ) 0).p (tape ⟨0,h⟩) :=
      witness _ _ tape pos (by simp [StarWalk.read,h])
    unfold raw at z
    rw [root v o.par ρ a.P h] at z
    exact z
  intro i hi hp
  have z := witness (a.raw o v ρ)
    (fun b => read v (o.par i) b = read v (o.par i) tape ∧ read v i b = read v i tape)
    tape pos ⟨rfl,rfl⟩
  unfold raw at z
  rw [joint v o.par ρ a.P i hi (o.prior i hp hi)] at z
  by_contra h
  simp [P,off w _ _ h] at z
def bill (B : ℝ) := (L : ℝ)*(a.r*(StarEdge.pairs L*a.r)/(1-StarEdge.pairs L*a.r)) +
  ∑ i ∈ range L, a.atom o B i
theorem block (B : ℝ)
    (near : ∀ x, |ρ.p x - (U w).p x| ≤ B*(U w).p x) (hl : (L : ℝ) < size V) (A : Finset V) :
    let q := a.sample o v ρ rootCap small
    |mean q (after (L := L) A)| ≤ A.card*a.bill o B/(size V-L) ∧
    ∀ tape, 0 < q.p tape → |after A tape - mean q (after A)| ≤ L/(size V-L) := by
  have dr := test_drift (a.raw o v ρ) (read v) L A a.r (1/size V) (a.atom o B)
    a.rp.le (a.limit o v ρ rootCap) small
    (feasible _ _ _ a.rp.le (a.limit o v ρ rootCap) small)
    (fun x _ i hi => a.decay o v ρ B near i hi x)
  refine normalized _ _ (removed (read v) L A) _ _ (A.card/size V) _
    hl (by positivity) ?_ (fun tape _ => removed_range _ _ _ _) ?_
  · intro tape ha
    obtain ⟨u,t⟩ := deletion v A tape (a.support o v ρ rootCap small tape ha).1
    unfold after
    rw [u,t,mul_div_cancel₀ _ w.pos.ne']
  simpa only [mul_one_div,bill,sample] using dr
theorem retention (B : ℝ)
    (near : ∀ x, |ρ.p x - (U w).p x| ≤ B*(U w).p x) (x y : V) (ne : x ≠ y) :
    |StarEdge.mass (a.sample o v ρ rootCap small).p
      (fun tape => x ∉ used tape ∧ y ∉ used tape) - ((size V-L)/size V)^2| ≤
      2*a.bill o B + max ((L : ℝ)^2*a.r^2/(1-StarEdge.pairs L*a.r))
      ((L*(1/size V))^2) := by
  unfold sample
  simp only [accepted_law,used_iff v]
  exact StarEdge.untouched (a.raw o v ρ).pos (a.raw o v ρ).total
    a.rp.le (a.limit o v ρ rootCap) small x y ne
    _ w.pos _ (fun i h => a.decay o v ρ B near i h x)
    (fun i h => a.decay o v ρ B near i h y)
end Plan
end
end StarKernel
namespace StarKernel
open Finset StarWalk StarLocal StarTree
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {L : ℕ} {w : Window V}
theorem reciprocal (hd : 0 < w.D) :
    |base w / size V - 1/(w.D*size V^2)| ≤ w.θ/w.D/vol w.N := by
  have m := w.pos
  have h := w.vpos
  rw [base,div_right_comm,div_self m.ne',
    show 1/vol w.N - 1/(w.D*size V^2) =
      -(vol w.N-w.D*size V^2)/(vol w.N*(w.D*size V^2)) by field_simp;ring,
    abs_div,abs_neg,abs_of_pos (show 0 < vol w.N*(w.D*size V^2) by positivity),div_le_iff₀ (by positivity)]
  refine w.volume.2.2.trans_eq ?_
  field_simp
namespace Plan
variable (a : Plan w) (o : Window.Order L) (v : V)
    (ρ : Law V) (rc : ∀ x, ρ.p x ≤ a.r) (small : StarEdge.pairs L*a.r < 1)
def cost (B : ℝ) (i : ℕ) :=
  a.r^2*(StarEdge.pairs L*a.r)/(1-StarEdge.pairs L*a.r) +
    (a.atom o B (o.par i)*a.r + (toll w/size V + w.θ/w.D/vol w.N))
def fee (B : ℝ) := 2*(∑ i ∈ indices L, a.cost o B i)
theorem directed (B : ℝ) (near : ∀ x, |ρ.p x - (U w).p x| ≤ B*(U w).p x)
    (hd : 0 < w.D) (x y : V) (ne : x ≠ y) (edge : y ∈ w.N x)
    (i : ℕ) (hi : i < L) (hp : 0 < i) :
    |StarEdge.mass (a.sample o v ρ rc small).p (arc o v x y i) -
        1/(w.D * size V^2)| ≤ a.cost o B i := by
  have l := o.prior i hp hi
  have h := a.decay o v ρ B near _ (l.trans hi) x
  rw [sample,accepted_law]
  have c := StarEdge.edge_after_rejection (a.raw o v ρ).pos (a.raw o v ρ).total
    a.rp.le (a.limit o v ρ rc) small (o.par i) i (l.trans hi) hi l.ne x y ne
  unfold cost arc
  refine (abs_sub_le _ _ _).trans (add_le_add c ?_)
  unfold raw
  rw [joint v o.par ρ a.P i hi l]
  refine (abs_sub_le _ ((U w).p x * (a.P x).p y) _).trans (add_le_add ?_ ?_)
  · rw [← sub_mul,abs_mul,abs_of_nonneg ((a.P x).pos y)]
    exact mul_le_mul h (a.capP x y) ((a.P x).pos y) ((abs_nonneg _).trans h)
  refine (abs_sub_le _ (base w / size V) _).trans (add_le_add ?_ (reciprocal hd))
  change |1/size V * weight w x y - _| ≤ _
  rw [one_div,inv_mul_eq_div,← sub_div,abs_div,abs_of_pos w.pos]
  exact div_le_div_of_nonneg_right (price w a.hk _ (errBound w) x y edge) w.pos.le
theorem anchored (B : ℝ) (near : ∀ x, |ρ.p x - (U w).p x| ≤ B*(U w).p x) (hd : 0 < w.D) (hl : 0 < L) (x y : V)
    (ne : x ≠ y) (edge : y ∈ w.N x) :
    |StarEdge.mass (a.sample o v ρ rc small).p
      (fun a => ∃ i ∈ indices L, present o v x y i a) -
      StarPrefix.rate (L := L) w| ≤ a.fee o B := by
  have d (u z : V) (h : u ≠ z) (t : z ∈ w.N u) (i : ℕ) (hi : i ∈ indices L) :
      |StarEdge.mass (a.sample o v ρ rc small).p (arc o v u z i) -
        1/(w.D * size V^2)| ≤ a.cost o B i :=
    a.directed o v ρ rc small B near hd u z h t i
      (mem_range.mp (mem_erase.mp hi).2) (Nat.pos_of_ne_zero (mem_erase.mp hi).1)
  rw [exclusive o v x y _ ne (fun t ha => (a.support o v ρ rc small t ha).1)]
  have r := StarEdge.tree_total (indices L) _ _ (a.cost o B) w.D (size V) 0
    (d x y ne edge) (d y x ne.symm ((w.sym x y).mp edge)) le_rfl
  have n : (indices L).card = L-1 := by rw [indices,card_erase_of_mem (mem_range.mpr hl),card_range]
  rw [sub_zero,add_zero,n] at r
  exact r
end Plan
end
end StarKernel
namespace StarFair
open StarHost StarLocal StarWalk StarStop Finset StarState StarClock StarKernel
open scoped Classical
noncomputable section
variable {S H I : Type} [Fintype S] {k n L : ℕ}
structure Move (W : S → Finset H) (s : S) where
  L : ℕ
  o : Window.Order L
  w : Window (W s)
  bal : Plan w
  v : W s
  ρ : Law (W s)
  cap : ∀ x, ρ.p x ≤ bal.r
  small : StarEdge.pairs L * bal.r < 1
  spare : (L : ℝ) < size (W s)
  B : ℝ
  bpos : 0 ≤ B
  start : ∀ x, |ρ.p x - (U w).p x| ≤ B*(U w).p x
  next : Tape L (W s) → S
  free : ∀ a, 0 < (bal.sample o v ρ cap small).p a → W (next a) = erase (W s) a
namespace Move
variable {W : S → Finset H} {s : S} (m : Move W s)
def q := m.bal.sample m.o m.v m.ρ m.cap m.small
def step := StarRun.push m.q m.next
def toll := size (W s)*m.bal.bill m.o m.B / (size (W s)-m.L)
def noise := (m.L : ℝ)/(size (W s)-m.L)
theorem drift (A : Finset H) (a : ℝ) :
    let g := fun t => (frac (W t) A-a) - (frac (W s) A-a)
    |mean m.step g| ≤ m.toll ∧
    ∀ t, 0 < m.step.p t → |g t - mean m.step g| ≤ m.noise := by
  intro g
  have eq (x) (hx : 0 < m.q.p x) : g (m.next x) = after (part (W s) A) x := by
    unfold g
    rw [m.free x hx,sub_sub_sub_cancel_right,update]
  have me : mean m.step g = mean m.q (after (part (W s) A)) := by
    rw [step,StarRun.pushmean]
    apply sum_congr rfl
    intro x _
    rcases (m.q.pos x).eq_or_lt with h|h
    · rw [← h,zero_mul,zero_mul]
    exact congrArg (m.q.p x * ·) (eq x h)
  have z := m.bal.block m.o m.v m.ρ m.cap m.small m.B m.start m.spare (part (W s) A)
  rw [me]
  constructor
  · have p := sub_pos.mpr m.spare
    have cost : 0 ≤ m.bal.bill m.o m.B := by
      have e := (m.bal.block m.o m.v m.ρ m.cap m.small m.B m.start m.spare univ).1
      have t := (abs_nonneg _).trans e
      rw [le_div_iff₀ p,zero_mul,card_univ] at t
      exact nonneg_of_mul_nonneg_right t m.w.pos
    exact z.1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_le_univ _) cost) p.le)
  intro t ht
  obtain ⟨x,hx,rfl⟩ := StarRun.preimage m.q m.next t ht
  rw [eq x hx]
  exact z.2 x hx
end Move
variable (W : S → Finset H) (T : I → Finset H) (ref : I → ℝ) (R : S → ℝ)
  (M : ℕ → (s : S) → Option (Move W s))
def process (j : ℕ) (s : S) : Law S :=
  match M j s with
  | none => pureLaw s
  | some m => m.step
def put (_ : ℕ) (_ t : S) := t
theorem control (c : ℝ) (n : ℕ) (hc : 0 ≤ c)
    (budget : ∀ j < n, ∀ s, ¬bad (dev W T ref) R s → ∀ m, M j s = some m →
      m.noise ≤ c ∧ ∀ x, 0 < m.q.p x → m.toll ≤ R (m.next x)-R s) :
    Control (process W M) put (dev W T ref) R c n := by
  have aux (j) (hj : j < n) (s) (hs : ¬bad (dev W T ref) R s) (i : I) (t : S)
      (ht : 0 < (process W M j s).p t) :
      |mean (process W M j s) (change put (dev W T ref i) j s)| ≤ R t - R s ∧
      |change put (dev W T ref i) j s t -
        mean (process W M j s) (change put (dev W T ref i) j s)| ≤ c := by
    cases h : M j s with
    | none =>
      have e : s = t := by
        by_contra ne
        simp [process,h,pureLaw,ne] at ht
      subst t
      simp [process,h,mean_pure,change,put,hc]
    | some m =>
      simp only [process,h] at ht ⊢
      obtain ⟨a,b⟩ := budget j hj s hs m h
      obtain ⟨x,hx,rfl⟩ := StarRun.preimage m.q m.next t ht
      exact ⟨(m.drift (T i) (ref i)).1.trans (b x hx),
        ((m.drift (T i) (ref i)).2 _ ht).trans a⟩
  exact ⟨fun j hj s hs i t ht => (aux j hj s hs i t ht).1,
    fun j hj s hs i t ht => (aux j hj s hs i t ht).2⟩
section
variable (s : State n H) (b : Fin L ↪ Fin n) (a : Tape L (pool s))
def beginLaw (s : State n H) (J : H → Finset H) (w : Window (pool s))
    (external : Option (Fin n))
    (ok : ∀ x, w.β * size (pool s) ≤ ((part (pool s) (J x)).card : ℝ)) :
    Law (pool s) :=
  match external with
  | none => U w
  | some i => uniform (part (pool s) (J (s.2.2 i)))
      (w.external _ (ok (s.2.2 i))).choose
def make (s : State n H) (t : s.1.val < n) (b : Fin L ↪ Fin n)
    (o : Window.Order L) (J : H → Finset H) (w : Window (pool s))
    (external : Option (Fin n)) (v : pool s)
    (ok : ∀ x, w.β * size (pool s) ≤ ((part (pool s) (J x)).card : ℝ))
    (bal : Plan w) (small : StarEdge.pairs L*bal.r < 1) (spare : (L : ℝ) < size (pool s)) :
    Move pool s where
  L := L
  o := o
  w := w
  bal := bal
  v := v
  ρ := beginLaw s J w external ok
  cap := by
    cases external with
    | none =>
              intro x
              exact (one_div_le_one_div_of_le (mul_pos w.db w.pos)
                ((w.deg x).trans (by exact_mod_cast card_le_univ _))).trans (le_max_left _ _)
    | some i => exact fun x => ((w.external _ (ok (s.2.2 i))).choose_spec x).trans (le_max_left _ _)
  small := small
  spare := spare
  B := if external = none then 0 else bal.r*size (pool s)
  bpos := by split; exact le_rfl; exact mul_nonneg bal.rp.le w.pos.le
  start := by
    cases external with
    | none => simp [beginLaw]
    | some i =>
      simp only [reduceCtorEq,if_false]
      exact bal.seed _ (fun x => ((w.external _ (ok (s.2.2 i))).choose_spec x).trans (le_max_left _ _))
  next := grow s t b
  free := fun _ _ => rfl
theorem realizes (t : s.1.val < n) (o : Window.Order L) (J : H → Finset H)
    (w : Window (pool s)) (host : w.N = nearGraph (pool s) J)
    (external : Option (Fin n)) (v : pool s)
    (ok : ∀ x, w.β * size (pool s) ≤ ((part (pool s) (J x)).card : ℝ))
    (bal : Plan w) (small : StarEdge.pairs L*bal.r < 1) (spare : (L : ℝ) < size (pool s))
    (ha : 0 < (make s t b o J w external v ok bal small spare).q.p a) :
    Function.Injective a ∧
    (∀ i : Fin L, ∀ h : 0 < i.val,
      place s b a (b i) ∈ J (place s b a (b ⟨o.par i,(o.prior _ h i.isLt).trans i.isLt⟩))) ∧
    (∀ j, external = some j → ∀ h : 0 < L, place s b a (b ⟨0,h⟩) ∈ J (s.2.2 j)) := by
  let m := make s t b o J w external v ok bal small spare
  have z := bal.support o v (beginLaw s J w external ok) m.cap small a ha
  refine ⟨z.1,?_,?_⟩
  · intro i h
    have e := z.2.2 i i.isLt h
    rw [host,adj] at e
    rw [newLabel,newLabel]
    simpa [StarWalk.read,(o.prior _ h i.isLt).trans i.isLt] using e
  intro j hj l
  subst external
  rw [newLabel]
  exact link J (pool s) (s.2.2 j) (w.external _ (ok (s.2.2 j))).choose (a ⟨0,l⟩) (z.2.1 l)
end
variable {p : Book H k}
structure Cell (p : Book H k) (j : ℕ) (s : State k H) where
  w : Window (pool s)
  host : w.N = nearGraph (pool s) p.J
  root : pool s
  ok : ∀ x, w.β * size (pool s) ≤ ((part (pool s) (p.J x)).card : ℝ)
  dp : 0 < w.D
  bal : Plan w
  small : StarEdge.pairs (p.L j) * bal.r < 1
variable {j : ℕ} {s : State k H}
def turn (hj : j < p.len) (v : p.Valid j s) (a : Cell p j s) : Move pool s :=
  make s (v.1.trans_lt (hj.trans_le p.fit)) (p.b j) (p.ord j) p.J a.w (p.parent j)
    a.root a.ok a.bal a.small (p.spare hj v)
theorem preserve (hj : j < p.len) (v : p.Valid j s) (a : Cell p j s)
    (u : Tape (p.L j) (pool s)) (hu : 0 < (turn hj v a).q.p u) :
    p.Valid (j+1) ((turn hj v a).next u) := by
  have clk := v.1.trans_lt (hj.trans_le p.fit)
  obtain ⟨inj,edges,root⟩ := realizes s (p.b j) u clk (p.ord j) p.J a.w a.host
    (p.parent j) a.root a.ok a.bal a.small (p.spare hj v) hu
  obtain ⟨one,free⟩ := StarState.preserve s (p.b j) u (p.past j) v.2.1 v.2.2.1 (p.fresh j hj) inj
  have old (x) (hx : x ∈ p.past j) : place s (p.b j) u x = s.2.2 x :=
    oldLabel s (p.b j) u x (disjoint_left.mp (p.fresh j hj) hx)
  refine ⟨congrArg Nat.succ v.1,?_,?_,?_,?_,?_,?_⟩
  · rw [p.next j hj]; exact one
  · rw [p.next j hj]; exact free
  · have q := (StarLocal.deletion a.root univ u inj).1
    change (erase (pool s) u).card + _ = _
    rw [p.add j hj]
    have cnt : (erase (pool s) u).card + p.L j = (pool s).card := by
      simp only [StarHost.erase,card_image_of_injective _ Subtype.val_injective]
      simp only [size,Fintype.card_coe] at q
      exact_mod_cast (eq_sub_iff_add_eq.mp q)
    have := v.2.2.2.1
    omega
  · change erase (pool s) u ⊆ pool p.start
    rw [erase_eq]
    exact sdiff_subset.trans v.2.2.2.2.1
  · intro x hx
    change place s (p.b j) u x ∈ pool p.start
    rw [p.next j hj] at hx
    rcases mem_union.mp hx with h|h
    · rw [old x h]
      exact v.2.2.2.2.2.1 x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rw [newLabel]
    exact v.2.2.2.2.1 (u i).property
  intro x y e
  change place s (p.b j) u y ∈ p.J (place s (p.b j) u x)
  rcases p.cover j hj x y e with h|⟨i,l,hi,par,rfl,rfl⟩|⟨i,hi,ext,rfl⟩
  · obtain ⟨xx,yy⟩ := p.ends j hj.le x y h
    rw [old x xx,old y yy]
    exact v.2.2.2.2.2.2 x y h
  · have hl : l = ⟨(p.ord j).par i,((p.ord j).prior _ hi i.isLt).trans i.isLt⟩ :=
      Fin.ext par.symm
    rw [hl]
    exact edges i hi
  · have hi' : i = ⟨0,p.active j hj⟩ := Fin.ext hi
    rw [hi',old x (p.ext j hj x ext)]
    exact root x ext (p.active j hj)
end
end StarFair
namespace StarFair
open StarHost StarLocal StarWalk StarStop Finset StarState StarClock StarKernel
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] (w : Window V)
def scale (β : ℝ) := 1/β+1/2
theorem calibrate (γ : ℝ) (hg : 0 < γ) (code : γ*size V ≤ w.k)
    (flat : 4*(2*w.θ/w.β) ≤ γ/2) :
    ∃ a : Plan w, a.r ≤ scale w.β/size V ∧ γ/4 ≤ a.δ ∧ a.δ ≤ 1 := by
  have m := w.pos
  have b := w.db
  have v := w.vpos
  have k := (mul_pos hg m).trans_le code
  have t : toll w ≤ (1/2)/size V := by
    rw [toll,div_le_div_iff₀ k m]
    linarith [mul_le_mul_of_nonneg_right flat m.le]
  have l : 1/size V ≤ base w := by
    rw [base,div_le_div_iff₀ m v]
    linarith [w.volume.2.1]
  have h : 0 < (1/2:ℝ)/size V := by positivity
  have e : 1/size V = (1/2:ℝ)/size V + (1/2:ℝ)/size V := by ring
  let a : Plan w := ⟨by exact_mod_cast k,by linarith⟩
  have lo : (1/2:ℝ)/size V ≤ a.low := by unfold Plan.low;linarith
  have cap : base w ≤ w.r := by
    rw [base,Window.r,div_le_div_iff₀ v (mul_pos b m)]
    linarith [w.volume.1]
  refine ⟨a,?_,?_,?_⟩
  · rw [scale,add_div,div_div]
    exact max_le (le_add_of_nonneg_right h.le) (add_le_add cap t)
  · calc
      _ = γ*size V*((1/2/size V)*(1/2/size V))*size V := by field_simp;ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul code
        (mul_self_le_mul_self h.le lo) (by positivity) k.le) m.le
  · obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by exact_mod_cast m : 0 < Fintype.card V)
    have bound (y : V) : a.δ * (U w).p y ≤ two a.P x y :=
      (a.minor y).trans (StarMix.twoStep _ _ _ a.lp.le (fun u z => (a.P u).pos z) a.common x y)
    have total : ∑ y, two a.P x y = 1 := by
      unfold two mean
      rw [sum_comm]
      simp only [← mul_sum, Law.total,mul_one]
    have f := sum_le_sum (s := univ) fun y _ => bound y
    simpa only [← mul_sum, Law.total,mul_one,total] using f
variable {L : ℕ}
def charge (o : Window.Order L) (A γ M B : ℝ) :=
  (L : ℝ)*(2*(A/M)*(StarEdge.pairs L*(A/M))) +
    ∑ i ∈ range L, (1-γ/4)^(o.depth i/2)*B*(1/M)
theorem chargeBound (a : Plan w) (o : Window.Order L) (A γ B b : ℝ)
    (cap : a.r ≤ A/size V) (lower : γ/4 ≤ a.δ) (upper : a.δ ≤ 1)
    (small : StarEdge.pairs L*(A/size V) ≤ 1/2) (hb : 0 ≤ b) (le : b ≤ B) :
    a.bill o b ≤ charge o A γ (size V) B := by
  have m := w.pos
  have l : 0 ≤ StarEdge.pairs L := sum_nonneg fun i _ => Nat.cast_nonneg _
  have r := a.rp
  have s := (mul_le_mul_of_nonneg_left cap l).trans small
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr upper)
        (sub_le_sub_left lower 1) _) le hb (pow_nonneg (by linarith) _)) (by positivity))
  calc
    _ ≤ 2*a.r*(StarEdge.pairs L*a.r) := by
      rw [div_le_iff₀ (by linarith : 0 < 1-StarEdge.pairs L*a.r)]
      linarith [mul_le_mul_of_nonneg_left s (show 0 ≤ a.r*(StarEdge.pairs L*a.r) by positivity)]
    _ ≤ _ := mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left cap l)
      (by positivity) (by linarith)
end
end StarFair
namespace StarFair
open StarHost StarLocal StarWalk StarStop Finset StarState StarClock StarKernel
open scoped Classical
noncomputable section
variable {H I : Type} {k : ℕ} (p : Book H k)
abbrev Tests (H I : Type) := (H ⊕ (H × H)) ⊕ I
def sets (T : I → Finset H) : Tests H I → Finset H := Sum.elim (test p.J) T
def drift (j : ℕ) (β γ : ℝ) :=
  let M := p.left j
  let A := scale β
  M*charge (p.ord j) A γ M (if p.parent j = none then 0 else A) / (M-p.L j)
structure Budget (T : I → Finset H) where
  ref : Tests H I → ℝ
  D : ℝ
  β : ℝ
  u : ℝ
  B : ℝ
  γ : ℝ
  K : ℕ → ℕ
  R : ℕ → ℝ
  c : ℝ
  gap : ℝ
  sym : ∀ x y, y ∈ p.J x ↔ x ∈ p.J y
  bp : 0 < β
  gp : 0 < γ
  cp : 0 < c
  margin : 0 < gap
  low : β ≤ D-(u+B)
  flat : 4*(2*(u+B)/β) ≤ γ/2
  degree : ∀ x, |ref (.inl (.inl x)) - D| ≤ u
  code : ∀ j < p.len, γ*p.left j ≤ K j ∧
    ∀ x y, (K j : ℝ) ≤ (ref (.inl (.inr (x,y)))-B)*p.left j
  small : ∀ j < p.len, StarEdge.pairs (p.L j)*(scale β/p.left j) ≤ 1/2
  noise : ∀ j < p.len, (p.L j:ℝ)/(p.left j-p.L j) ≤ c
  grow : ∀ j < p.len, drift p j β γ ≤ R (j+1) - R j
  bound : ∀ j ≤ p.len, R j ≤ B
  start : ∀ i, |frac (pool p.start) (sets p T i) - ref i| + gap ≤ R 0
namespace Budget
variable {p} {T : I → Finset H} (b : Budget p T)
def radius (s : State k H) := b.R s.1.val
def Y := dev pool (sets p T) b.ref (S := State k H)
def Good (j : ℕ) (s : State k H) :=
  j < p.len ∧ p.Valid j s ∧ ¬bad b.Y b.radius s
theorem cell {j : ℕ} {s : State k H} (h : b.Good j s) :
    ∃ a : Cell p j s, (turn h.1 h.2.1 a).noise ≤ b.c ∧
    (turn h.1 h.2.1 a).toll ≤ b.R (j+1) - b.R j := by
  obtain ⟨hj,v,g⟩ := h
  have m := p.amount v
  have sp := p.spare hj v
  have pos := lt_of_le_of_lt (Nat.cast_nonneg (α := ℝ) _) sp
  have pp : 0 < ((pool s).card:ℝ) := by simpa [size] using pos
  have ok (i) : |frac (pool s) (test p.J i) - b.ref (.inl i)| ≤ b.B := by
    have z := lt_of_not_ge (show ¬b.radius s ≤ |b.Y (.inl i) s| from fun e => g ⟨_,e⟩)
    exact z.le.trans (by unfold radius;rw [v.1];exact b.bound j hj.le)
  obtain ⟨⟨w,nw,dw,tw,bw,kw⟩,roots⟩ :=
    tests (pool s) p.J b.sym (fun i => b.ref (.inl i)) b.D b.β b.u b.B (b.K j)
      pp b.bp b.low b.degree (fun x y => by
        have f := (b.code j hj).2 x y
        rw [m] at f
        simpa [size] using f) ok
  obtain ⟨a,cap,lower,upper⟩ := calibrate w b.γ b.gp
    (by rw [kw,← m]; exact (b.code j hj).1) (by rw [tw,bw];exact b.flat)
  rw [bw] at cap
  have sm := b.small j hj
  rw [m] at sm
  have l : 0 ≤ StarEdge.pairs (p.L j) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have x := (mul_le_mul_of_nonneg_left cap l).trans sm
  obtain ⟨i,hi⟩ := card_pos.mp (by exact_mod_cast pp : 0 < (pool s).card)
  have theta := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (w.spread ⟨i,hi⟩)) w.pos
  have dp : 0 < w.D := by linarith [w.low,w.db]
  let z : Cell p j s := ⟨w,nw,⟨i,hi⟩,by rw [bw];exact roots,dp,a,x.trans_lt (by norm_num)⟩
  refine ⟨z,?_,?_⟩
  · have f := b.noise j hj
    rw [m] at f
    exact f
  have f := b.grow j hj
  unfold drift at f
  rw [m] at f
  refine le_trans ?_ f
  let t := turn hj v z
  have e : t.B ≤ (if p.parent j = none then 0 else scale b.β) := by
    change (if p.parent j = none then 0 else a.r * size (pool s)) ≤ _
    split
    · exact le_rfl
    exact (le_div_iff₀ pos).mp cap
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (chargeBound w a (p.ord j) _ _ _ t.B cap lower upper sm t.bpos e) pos.le)
    (sub_nonneg.mpr sp.le)
def chooseMove (j : ℕ) (s : State k H) : Option (Move pool s) :=
  if h : b.Good j s then some (turn h.1 h.2.1 (b.cell h).choose) else none
theorem live {j : ℕ} {s : State k H} {m : Move pool s} (h : b.chooseMove j s = some m) :
    m.noise ≤ b.c ∧ ∀ x, 0 < m.q.p x →
      m.toll ≤ b.radius (m.next x) - b.radius s ∧ p.Valid (j+1) (m.next x) := by
  unfold chooseMove at h
  split at h
  · rename_i good
    cases h
    have f := (b.cell good).choose_spec
    refine ⟨f.1,fun x hx => ⟨?_,preserve good.1 good.2.1 _ x hx⟩⟩
    change _ ≤ b.R (s.1.val+1) - b.R s.1.val
    rw [good.2.1.1]
    exact f.2
  contradiction
variable [Fintype H] [Fintype I]
def Trace := safeTrace (process pool b.chooseMove) put b.Y b.radius p.start
end Budget
end
end StarFair
namespace StarFair
open StarHost StarLocal StarWalk StarStop Finset StarState StarClock StarConvert StarFive
open scoped Classical
noncomputable section
variable {H I : Type} [Fintype H] [Fintype I] {n d K l q : ℕ} {p : ℕ → ℕ} {f : ℕ → Fin n}
    (a : Calendar p d K (range l) (q+1)) (fi : Set.InjOn f ↑(range l))
    (J : H → Finset H) (W : Finset H) (x₀ : H) (fit : l ≤ n) (room : l < W.card)
variable {k : ℕ} (c : Book H k) (T : I → Finset H)
def radiusAt (g : ℝ) (j : ℕ) := g + ∑ i ∈ range j, drift c i (4/5) (1/2)
end
end StarFair
namespace StarSupply
open Finset StarEarly StarMargin StarFactor SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ}
end
end StarSupply
namespace StarSupply
open Finset
open scoped Classical
noncomputable section
end
end StarSupply
namespace StarSupply
open Finset StarFactor
open scoped Classical
noncomputable section
variable {n : ℕ} (J : Rows (Fin n))
def score (A : Finset (Fin n)) : ℕ := ∑ x ∈ A, ∑ y ∈ A, if y ∈ J x then 1 else 0
theorem increment (sy : Sym J) (ir : ∀ x, x ∉ J x)
    (B : Finset (Fin n)) (x : Fin n) (hx : x ∉ B) :
    score J (insert x B) = score J B + 2*(B ∩ J x).card := by
  have e : (∑ y ∈ B, if y ∈ J x then 1 else 0 : ℕ) = (B ∩ J x).card := by
    rw [← sum_filter,show B.filter (fun y => y ∈ J x) = B ∩ J x by ext;simp]
    simp
  have f : (∑ y ∈ B, if x ∈ J y then 1 else 0 : ℕ) = (B ∩ J x).card := by
    simpa only [sy x] using e
  unfold score
  rw [sum_insert hx]
  simp only [sum_insert hx,if_neg (ir x),zero_add,sum_add_distrib,e,f]
  omega
theorem denseSet (sy : Sym J) (ir : ∀ x, x ∉ J x) (hd : ∀ x, 8*n ≤ 9*(J x).card)
    (L : ℕ) (_lp : 3 ≤ L) (W : Finset (Fin n)) (room : n+18*L ≤ 3*W.card) :
    ∃ A ⊆ W, A.card = 6*L ∧ ∀ x ∈ A, 3*L ≤ (A ∩ J x).card := by
  obtain ⟨A,hA,best⟩ := exists_max_image (W.powersetCard (6*L)) (score J)
    (powersetCard_nonempty.mpr (by omega))
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hA
  refine ⟨A,sub,sz,?_⟩
  intro x hx
  let B := A.erase x
  let D := W \ B
  have c : B.card+1 = 6*L := (card_erase_add_one hx).trans sz
  have bw : B ⊆ W := (erase_subset x A).trans sub
  have z : n ≤ 3*D.card := by unfold D;rw [card_sdiff_of_subset bw];omega
  have d : 0 < D.card := by unfold D;rw [card_sdiff_of_subset bw];omega
  have h (y) (hy : y ∈ D) : (B ∩ J y).card ≤ (A ∩ J x).card := by
    obtain ⟨yw,yb⟩ := mem_sdiff.mp hy
    have f := best (insert y B) (mem_powersetCard.mpr ⟨insert_subset yw bw,
      by rw [card_insert_of_notMem yb]; exact c⟩)
    have e : insert x B = A := insert_erase hx
    have q := increment J sy ir B x (notMem_erase _ _)
    rw [e] at q
    rw [increment J sy ir B y yb,q] at f
    exact le_trans (show (B ∩ J y).card ≤ (B ∩ J x).card by omega)
      (card_le_card (inter_subset_inter_right (erase_subset x A)))
  have cross : ∑ y ∈ D, (B ∩ J y).card = ∑ y ∈ B, (D ∩ J y).card := by
    have eq (X : Finset (Fin n)) (u : Fin n) :
        (X ∩ J u).card = ∑ v ∈ X, if v ∈ J u then 1 else 0 := by
      rw [← sum_filter,show X.filter (fun v => v ∈ J u) = X ∩ J u by ext;simp];simp
    simp only [eq]
    conv => lhs; rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun v _ => by simp only [sy v y]
  have low (y : Fin n) : 2*D.card ≤ 3*(D ∩ J y).card := by
    have a := card_union_add_card_inter D (J y)
    have b := card_le_univ (D ∪ J y)
    rw [Fintype.card_fin] at b
    have t := hd y
    omega
  have s := sum_le_sum (s := B) fun y _ => low y
  have t := sum_le_sum h
  rw [sum_const,smul_eq_mul,← mul_sum,← cross] at s
  rw [sum_const,smul_eq_mul] at t
  apply Nat.le_of_mul_le_mul_left _ d
  nlinarith [Nat.mul_le_mul_left D.card (show 3*(3*L) ≤ B.card*2 by omega)]
end
end StarSupply
namespace StarSupply
open Finset StarFactor
open scoped Classical
noncomputable section
variable {n L : ℕ} (J : Rows (Fin n))
abbrev Dense (L : ℕ) (A : Finset (Fin n)) :=
  A.card = 6*L ∧ ∀ x ∈ A, 3*L ≤ (A ∩ J x).card
theorem palettes (sy : Sym J) (ir : ∀ x, x ∉ J x) (hd : ∀ x, 8*n ≤ 9*(J x).card)
    (lp : 3 ≤ L) (W : Finset (Fin n)) :
    ∃ P : Finset (Finset (Fin n)), (∀ A ∈ P, A ⊆ W ∧ Dense J L A) ∧
      (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
      3*W.card < 18*L*P.card+n+18*L := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases r : n+18*L ≤ 3*W.card
    · obtain ⟨A,sub,sz,high⟩ := denseSet J sy ir hd L lp W r
      have c : (W \ A).card + 6*L = W.card := by
        rw [card_sdiff_of_subset sub,← sz]
        exact Nat.sub_add_cancel (card_le_card sub)
      obtain ⟨P,h,d,cnt⟩ := ih (W \ A)
        (ssubset_iff_of_subset sdiff_subset |>.mpr (by
          obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
          exact ⟨x,sub hx,fun a => (mem_sdiff.mp a).2 hx⟩))
      have dis (B) (hb : B ∈ P) : Disjoint B A :=
        disjoint_left.mpr fun _ x => (mem_sdiff.mp ((h B hb).1 x)).2
      have ne : A ∉ P := fun e => by
        have z := disjoint_self.mp (dis A e)
        rw [show A = ∅ from z,card_empty] at sz
        omega
      refine ⟨insert A P,?_,?_,?_⟩
      · intro B hb
        rcases mem_insert.mp hb with rfl|e
        · exact ⟨sub,sz,high⟩
        exact ⟨(h B e).1.trans sdiff_subset,(h B e).2⟩
      · intro B hb C hc no
        rcases mem_insert.mp hb with rfl|e <;> rcases mem_insert.mp hc with rfl|f
        · exact (no rfl).elim
        · exact (dis _ f).symm
        · exact dis _ e
        · exact d _ e _ f no
      rw [card_insert_of_notMem ne]
      nlinarith
    exact ⟨∅,by simp,by simp,by simp;omega⟩
theorem reserve (sy : Sym J) (lp : 3 ≤ L) (A D : Finset (Fin n)) (d : Dense J L A)
    (three : D.card ≤ 3) (common : 2*L ≤ (A.filter fun x => ∀ y ∈ D, y ∈ J x).card)
    (ir : ∀ x, x ∉ J x) :
    let Z := A \ D
    Disjoint D Z ∧ Z.card ≤ 6*L ∧
      2*L ≤ (Z.filter fun x => ∀ y ∈ D, x ∈ J y).card ∧
      ∀ x ∈ Z, 2*L ≤ (Z ∩ J x).card := by
  intro Z
  refine ⟨disjoint_left.mpr (fun _ h g => (mem_sdiff.mp g).2 h),
    (card_le_card sdiff_subset).trans_eq d.1,common.trans (card_le_card ?_),?_⟩
  · intro x h
    obtain ⟨hx,h⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,fun h' => ir x (h x h')⟩,
      fun y hy => (sy x y).mp (h y hy)⟩
  intro x hx
  have z := d.2 x (mem_sdiff.mp hx).1
  have e : Z ∩ J x = (A ∩ J x) \ D := by ext; simp [Z];tauto
  rw [e]
  exact le_trans (by omega : 2*L ≤ (A ∩ J x).card - D.card) (le_card_sdiff _ _)
end
end StarSupply
namespace StarSupply
open Finset StarFactor
open scoped Classical
noncomputable section
variable {n L : ℕ} (J : Rows (Fin n))
theorem scarce (P : Finset (Finset (Fin n)))
    (dis : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (X : Finset (Fin n)) (k : ℕ) (h : ∀ A ∈ P, k ≤ (A ∩ X).card) :
    P.card*k ≤ X.card := by
  rw [← smul_eq_mul,← sum_const]
  refine (sum_le_sum h).trans ?_
  rw [← card_biUnion (show (P:Set (Finset (Fin n))).PairwiseDisjoint (fun A => A ∩ X) from
    fun A ha B hb ne => (dis A ha B hb ne).mono inter_subset_left inter_subset_left)]
  exact card_le_card (fun _ h' => by
    obtain ⟨_,_,e⟩ := mem_biUnion.mp h'
    exact (mem_inter.mp e).2)
def options (P : Finset (Finset (Fin n))) (L : ℕ) (D U : Finset (Fin n)) :=
  P.filter fun A => 2*L ≤ (A.filter fun x => ∀ y ∈ D, y ∈ J x).card ∧ Disjoint A U
theorem plentiful (sy : Sym J) (hd : ∀ x, 8*n ≤ 9*(J x).card)
    (P : Finset (Finset (Fin n))) (d : ∀ A ∈ P, Dense J L A)
    (dis : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (cnt : 3*n < 18*L*P.card+n+18*L)
    (D U : Finset (Fin n)) (three : D.card ≤ 3) (few : U.card ≤ 6)
    (big : 768*L ≤ n) (lp : 3 ≤ L) :
    n + 96*L < (options J P L D U).card * (96*L) := by
  let X := D.biUnion fun y => (J y)ᶜ
  have small : 3*X.card ≤ n := by
    have h (y : Fin n) : ((J y)ᶜ).card ≤ n/9 := by
      rw [card_compl,Fintype.card_fin]
      have := hd y
      omega
    have a := (card_biUnion_le (s := D) (t := fun y => (J y)ᶜ)).trans
      (sum_le_sum fun y _ => h y)
    rw [sum_const,smul_eq_mul] at a
    unfold X
    have := a.trans (Nat.mul_le_mul_right _ three)
    omega
  let B := P.filter (fun A => (A.filter fun x => ∀ y ∈ D, y ∈ J x).card < 2*L)
  let F := P.filter fun A => ¬Disjoint A U
  have b := scarce B (fun _ ha _ hb => dis _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1)
    X (4*L) (by
      intro A ha
      obtain ⟨hp,hb⟩ := mem_filter.mp ha
      have e : A.filter (fun x => ∀ y ∈ D, y ∈ J x) = A \ X := by
        ext x
        simp [X,sy x]
      rw [e] at hb
      have z := (d _ hp).1
      have t := card_sdiff_add_card_inter A X
      omega)
  have f := scarce F (fun _ ha _ hb => dis _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1)
    U 1 (by
      intro A ha
      obtain ⟨_,h⟩ := mem_filter.mp ha
      exact card_pos.mpr (not_disjoint_iff_nonempty_inter.mp h))
  let O := options J P L D U
  have sub : P ⊆ O ∪ (B ∪ F) := by
    intro A h
    simp only [O,options,B,F,mem_union,mem_filter,h,true_and]
    by_cases e : Disjoint A U
    · simp [e];omega
    simp [e]
  have h := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  have ff : F.card ≤ 6 := by omega
  have j := Nat.mul_le_mul_left L h
  have u := Nat.mul_le_mul_left L ff
  change n + 96*L < O.card * (96*L)
  nlinarith
variable {V : Type} [DecidableEq V] [Nonempty V]
theorem allocate (I : Finset ℕ) (O : ℕ → Finset V) (N : ℕ → Finset ℕ)
    (cap : ℕ) (_pos : 0 < cap) (sym : ∀ i j, j ∈ N i → i ∈ N j)
    (few : ∀ i, (N i).card ≤ 1)
    (lots : ∀ i ∈ I, I.card+cap < (O i).card * cap) :
    ∃ f : ℕ → V, (∀ i ∈ I, f i ∈ O i) ∧
      (∀ i ∈ I, ∀ j ∈ I, j ∈ N i → i ≠ j → f i ≠ f j) ∧
      ∀ x, (I.filter fun i => f i = x).card ≤ cap := by
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.choice inferInstance,by simp,by simp,by simp⟩
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi] at lots
    obtain ⟨f,ok,ne,bd⟩ := ih (fun j hj => by
      have := lots j (mem_insert_of_mem hj)
      omega)
    let F := (N i).image f
    let A := O i \ F
    have fa : F.card ≤ 1 := card_image_le.trans (few i)
    have more : I.card < A.card*cap := by
      have l := le_card_sdiff F (O i)
      have h := Nat.mul_le_mul_right cap (show (O i).card ≤ A.card + 1 by unfold A;omega)
      have t := lots i (mem_insert_self _ _)
      nlinarith
    have pick : ∃ x ∈ A, (I.filter fun j => f j = x).card < cap := by
      by_contra! h
      have y := sum_le_sum h
      rw [sum_const,smul_eq_mul] at y
      rw [← card_biUnion (show (A:Set V).PairwiseDisjoint
        (fun x => I.filter fun j => f j = x) from fun x _ z _ no =>
          disjoint_left.mpr fun _ u v => no ((mem_filter.mp u).2.symm.trans (mem_filter.mp v).2))] at y
      exact more.not_ge (y.trans (card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)))
    obtain ⟨x,hx,lt⟩ := pick
    have avoid (j) (e : j ∈ N i) : x ≠ f j := fun h =>
      (mem_sdiff.mp hx).2 (mem_image.mpr ⟨j,e,h.symm⟩)
    let g := fun j => if j = i then x else f j
    have old (j) (h : j ∈ I) : g j = f j := if_neg (by rintro rfl;contradiction)
    refine ⟨g,?_,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|h
      · simpa [g] using (mem_sdiff.mp hx).1
      rw [old _ h];exact ok _ h
    · intro u hu v hv h z
      rcases mem_insert.mp hu with rfl|a <;> rcases mem_insert.mp hv with rfl|b
      · exact (z rfl).elim
      · rw [old _ b];simpa [g] using (avoid _ h)
      · rw [old _ a];simpa [g] using (avoid _ (sym _ _ h)).symm
      rw [old _ a,old _ b];exact ne _ a _ b h z
    intro z
    have e : (I.filter fun j => g j = z) = I.filter fun j => f j = z :=
      filter_congr fun j hj => by rw [old _ hj]
    rw [filter_insert,e]
    split
    · rename_i h
      have hxz : x = z := by simpa [g] using h
      rw [← hxz]
      exact (card_insert_le _ _).trans lt
    exact bd z
end
end StarSupply
namespace StarSupply
open Finset StarFactor
open scoped Classical
noncomputable section
variable {n L : ℕ} (J : Rows (Fin n))
    (I : Finset ℕ) (D f : ℕ → Finset (Fin n))
def span (x : Fin n) :=
  ((I.filter fun i => x ∈ D i).biUnion f) ∪
    ((I.filter fun i => x ∈ f i).biUnion fun i => f i ∪ D i)
theorem spanSym : Sym (span I D f) := by
  intro x y
  simp only [span,mem_union,mem_biUnion,mem_filter]
  constructor <;> rintro (⟨i,⟨hi,h⟩,e⟩|⟨i,⟨hi,h⟩,e|e⟩)
  all_goals first
    | exact Or.inr ⟨i,⟨hi,e⟩,Or.inr h⟩
    | exact Or.inr ⟨i,⟨hi,e⟩,Or.inl h⟩
    | exact Or.inl ⟨i,⟨hi,e⟩,h⟩
theorem spanCost (three : ∀ i ∈ I, (D i).card ≤ 3)
    (hits : ∀ x, (I.filter fun i => x ∈ D i).card ≤ 4)
    (size : ∀ i ∈ I, (f i).card = 6*L)
    (same : ∀ i ∈ I, ∀ j ∈ I, ∀ x, x ∈ f i → x ∈ f j → f i = f j)
    (load : ∀ A, (I.filter fun i => f i = A).card ≤ 96*L) (x : Fin n) :
    (span I D f x).card ≤ 318*L := by
  let X := I.filter fun i => x ∈ D i
  let Y := I.filter fun i => x ∈ f i
  have a : (X.biUnion f).card ≤ 4*(6*L) := by
    refine card_biUnion_le.trans ((sum_le_sum fun i hi => (size i (mem_filter.mp hi).1).le).trans ?_)
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (hits x)
  have b : (Y.biUnion fun i => f i ∪ D i).card ≤ 6*L+96*L*3 := by
    by_cases h : Y.Nonempty
    · obtain ⟨i,hi⟩ := h
      obtain ⟨e,t⟩ := mem_filter.mp hi
      have eq (j) (hj : j ∈ Y) := same j (mem_filter.mp hj).1 i e x (mem_filter.mp hj).2 t
      have z : Y.card ≤ 96*L :=
        (card_le_card fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).1,eq j hj⟩).trans (load (f i))
      have sub : (Y.biUnion fun j => f j ∪ D j) ⊆ f i ∪ Y.biUnion D := by
        intro v hv
        obtain ⟨j,hj,hv⟩ := mem_biUnion.mp hv
        rw [eq _ hj] at hv
        exact mem_union.mpr ((mem_union.mp hv).imp_right fun u => mem_biUnion.mpr ⟨j,hj,u⟩)
      refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (size i e).le ?_))
      refine card_biUnion_le.trans ((sum_le_sum fun j hj => three j (mem_filter.mp hj).1).trans ?_)
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ z
    simp [not_nonempty_iff_eq_empty.mp h]
  exact (card_union_le _ _).trans ((Nat.add_le_add a b).trans (by omega))
end
end StarSupply
namespace StarSupply
open Finset StarFactor SimpleGraph
open scoped Classical
noncomputable section
variable {n L : ℕ} {S : Finset ℕ}
end
end StarSupply
namespace StarSupply
open Finset SimpleGraph StarEarly
open scoped Classical
noncomputable section
variable {n : ℕ}
theorem endpointCount {n : ℕ} (u a : ℕ → Fin n)
    (inj : ∀ i < n, ∀ j < n, u i = u j → i = j) (v : Fin n) :
    ((range (n-1)).filter fun i => v ∈ ({u i,u (i+1),a i} : Finset (Fin n))).card ≤
      ((range (n-1)).filter fun i => a i = v).card + 2 := by
  let B := fun j => (range (n-1)).filter fun i => u (i+j) = v
  have bd (j : ℕ) (hj : j ≤ 1) : (B j).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi k hk
    simp only [B, mem_filter, mem_range] at hi hk
    have eq := inj (i+j) (by omega) (k+j) (by omega) (hi.2.trans hk.2.symm)
    omega
  let Q := (range (n-1)).filter fun i => a i = v
  have sub : ((range (n-1)).filter fun i => v ∈ ({u i,u (i+1),a i} : Finset (Fin n))) ⊆
      Q ∪ (B 0 ∪ B 1) := by
    intro i hi
    simp only [mem_filter,mem_insert,mem_singleton] at hi
    rcases hi with ⟨hi,h|h|h⟩
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hi,h.symm⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hi,h.symm⟩))
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h.symm⟩)
  apply (card_le_card sub).trans
  have x := card_union_le Q (B 0 ∪ B 1)
  have y := card_union_le (B 0) (B 1)
  have z := bd 0 (by decide)
  have w := bd 1 (by decide)
  change _ ≤ Q.card + 2
  omega
end
end StarSupply
namespace StarSum
open Finset StarFair StarClock StarState StarLocal StarFive StarConvert
open scoped Classical
noncomputable section
variable {l d K R : ℕ}
def mass (o : Window.Order l) (ρ : ℝ) :=
  ∑ i ∈ range l, ρ^(o.depth i/2)
theorem depth (o : Window.Order l) (ρ : ℝ) (hp : 0 ≤ ρ) (hu : ρ ≤ 1)
    (s : ((range l).filter fun i => o.depth i < 2*R).card ≤ (d+1)^(2*R)) :
    mass o ρ ≤ (d+1:ℝ)^(2*R) + l*ρ^R := by
  calc
    _ ≤ ∑ i ∈ range l, ((if o.depth i < 2*R then (1:ℝ) else 0) + ρ^R) := by
      apply sum_le_sum
      intro i _
      split
      · exact (pow_le_one₀ hp hu).trans (le_add_of_nonneg_right (pow_nonneg hp _))
      · rw [zero_add];exact pow_le_pow_of_le_one hp hu (by omega)
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
        card_range,mul_one]
      exact add_le_add (by exact_mod_cast s) le_rfl
theorem pairs (h : ℝ) (b : (l:ℝ) ≤ h) :
    2*StarEdge.pairs l ≤ h^2 := by
  rw [StarEdge.pairs_eq]
  nlinarith [Nat.cast_nonneg (α := ℝ) l]
theorem splitCharge (o : Window.Order l) (A γ M B : ℝ)
    (m : 0 < M) (z : (l:ℝ) < M) :
    M*charge o A γ M B/(M-l) =
      l*A^2*(2*StarEdge.pairs l)/(M*(M-l)) + B*mass o (1-γ/4)/(M-l) := by
  unfold charge mass
  simp only [← sum_mul]
  have t := sub_pos.mpr z
  field_simp
theorem single (o : Window.Order l) (A γ M X h : ℝ)
    (ha : 0 ≤ A) (hg : 0 < γ) (gu : γ ≤ 1) (xp : 0 < X)
    (b : (l:ℝ) ≤ h) (room : X ≤ M-l)
    (s : ((range l).filter fun i => o.depth i < 2*R).card ≤ (d+1)^(2*R))
    (P : Prop) [Decidable P] :
    M*charge o A γ M (if P then 0 else A)/(M-l) ≤
      (l:ℝ)*(A^2*h^2/X^2 + A*(1-γ/4)^R/X) +
      (if P then 0 else A*(d+1:ℝ)^(2*R)/X) := by
  have nn : 0 ≤ (l:ℝ) := by positivity
  have m : X ≤ M := by linarith
  have hρ : 0 ≤ 1-γ/4 := by linarith
  rw [splitCharge _ _ _ _ _ (xp.trans_le m) (by linarith),mul_add,add_assoc]
  apply add_le_add
  · rw [← mul_div_assoc,← mul_assoc (l:ℝ) (A^2) (h^2)]
    refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (pairs h b) (by positivity))
      (by positivity) ?_
    rw [sq]
    exact mul_le_mul m room xp.le (xp.trans_le m).le
  split
  · rw [zero_mul,zero_div]; positivity
  have u := depth o _ hρ (by linarith) s
  refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left u ha) xp room).trans_eq ?_
  ring
end
end StarSum
namespace StarSum
open Finset StarFair StarClock StarState StarLocal StarFive StarConvert
open scoped Classical
noncomputable section
variable {H I : Type} [Fintype H] {k l d K R q : ℕ} {p : ℕ → ℕ} {f : ℕ → Fin k}
def width (d K : ℕ) : ℝ := 1+(d:ℝ)*K
structure Fit (c : Book H k) (d K : ℕ) (α : ℝ) : Prop where
  pos : 0 < c.len
  free : α*size H ≤ c.left c.len
  high : ∀ j < c.len, (c.L j:ℝ) ≤ width d K
  low : (c.len-1)*K ≤ Fintype.card H
  first : c.parent 0 = none
  shallow : ∀ j < c.len, ∀ r : ℕ,
    ((range (c.L j)).filter fun i => (c.ord j).depth i < r).card ≤ (d+1)^r
theorem realFit (G : SimpleGraph (Fin k)) (B : Finset (Fin k))
    (u : Listing G B l f p) (deg : G.maxDegree ≤ d) (a : Calendar p d K (range l) (q+1))
    (J : H → Finset H) (W : Finset H) (v : H) (fit : l ≤ k) (room : l < W.card)
    (α : ℝ) (space : α*size H ≤ (W.card:ℝ)-l) (few : q*K < l) :
    Fit (realBook a u.inj J W v fit room) d K α := by
  refine ⟨Nat.succ_pos _,?_,?_,?_,?_,?_⟩
  · change α*size H ≤ (W.card:ℝ)-((a.past (q+1)).image f).card
    rwa [a.finish,card_image_of_injOn u.inj,card_range]
  · intro j _
    change ((block a j).card:ℝ) ≤ _
    unfold width block
    exact_mod_cast a.high _ (Nat.lt_succ_of_le (min_le_right j q))
  · exact few.le.trans (room.le.trans (card_le_univ _))
  · simp only [realBook,(a.first 0 (Nat.succ_pos _)).mpr rfl,if_true]
  · intro j _ r
    exact (piece a j).shallow (StarConvert.sub a j) (u.degree deg) r
variable {c : Book H k} {α : ℝ}
theorem Fit.room (b : Fit c d K α) (j) (hj : j < c.len) :
    α*size H ≤ c.left j - c.L j := by
  have h : ((c.past j).card:ℝ)+c.L j ≤ (c.past c.len).card := by
    exact_mod_cast (show (c.past j).card+c.L j ≤ (c.past c.len).card from
      (c.add j hj).symm.trans_le (c.monotone _ _ hj le_rfl))
  have f := b.free
  unfold Book.left at *
  linarith
omit [Fintype H] in
theorem sumL (c : Book H k) (j) (hj : j ≤ c.len) :
    ∑ i ∈ range j, (c.L i:ℝ) = (c.past j).card := by
  induction j with
  | zero => simp [c.empty]
  | succ j ih => rw [sum_range_succ,ih (by omega),c.add j hj,Nat.cast_add]
theorem Fit.length (_b : Fit c d K α) : c.len ≤ Fintype.card H := by
  have z : c.len ≤ (c.past c.len).card := by
    have t := sum_le_sum (s := range c.len) fun j hj => (show 1 ≤ c.L j from c.active j (mem_range.mp hj))
    have e : ∑ i ∈ range c.len, c.L i = (c.past c.len).card := by
      exact_mod_cast sumL c c.len le_rfl
    simpa [e] using t
  exact z.trans (c.room.le.trans (card_le_univ _))
omit [Fintype H] in
theorem exceptions (c : Book H k) (e : c.parent 0 = none) (z : ℝ) (hz : 0 ≤ z)
    (j) (hj : j ≤ c.len) :
    (∑ i ∈ range j, if c.parent i = none then 0 else z) ≤ ((c.len-1:ℕ):ℝ)*z := by
  cases j with
  | zero => simp;positivity
  | succ j =>
    rw [sum_range_succ',if_pos e,add_zero]
    calc
      _ ≤ ∑ _i ∈ range j, z := sum_le_sum fun _ _ => by split <;> first | exact hz | exact le_rfl
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,card_range]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show j ≤ c.len-1 by omega)) hz
def upper (d K R : ℕ) (A γ α n : ℝ) :=
  A^2*width d K^2/(α^2*n) + A/α*((1-γ/4)^R + (d+1:ℝ)^(2*R)/K)
theorem prefixBound (b : Fit c d K α) (ap : 0 < α) (kp : 0 < K)
    (β γ : ℝ) (bp : 0 < β) (gp : 0 < γ) (gu : γ ≤ 1) (R j : ℕ) (hj : j ≤ c.len) :
    ∑ i ∈ range j, drift c i β γ ≤ upper d K R (scale β) γ α (size H) := by
  let A := scale β
  let n := size H
  have np : 0 < n := by unfold n size;exact_mod_cast b.pos.trans_le b.length
  have ha : 0 < A := by unfold A scale;positivity
  have k' : 0 < (K:ℝ) := by positivity
  have hr : 0 ≤ 1-γ/4 := by linarith
  let D := A^2*width d K^2/(α*n)^2 + A*(1-γ/4)^R/(α*n)
  let E := A*(d+1:ℝ)^(2*R)/(α*n)
  have dp : 0 ≤ D := by unfold D;positivity
  have ep : 0 ≤ E := by unfold E;positivity
  have z : ((c.len-1:ℕ):ℝ) ≤ n/K := (le_div_iff₀ k').mpr (by unfold n size;exact_mod_cast b.low)
  calc
    _ ≤ ∑ i ∈ range j, ((c.L i:ℝ)*D + if c.parent i = none then 0 else E) := by
      apply sum_le_sum
      intro i hi
      have h := (mem_range.mp hi).trans_le hj
      exact single (c.ord i) A γ _ _ _ ha.le gp gu (mul_pos ap np)
        (b.high i h) (b.room i h) (b.shallow i h (2*R)) _
    _ ≤ n*D + n/K*E := by
      rw [sum_add_distrib,← sum_mul,sumL c j hj]
      refine add_le_add (mul_le_mul_of_nonneg_right ?_ dp)
        ((exceptions c b.first E ep j hj).trans (mul_le_mul_of_nonneg_right z ep))
      unfold n size;exact_mod_cast (c.monotone _ _ hj le_rfl).trans (c.room.le.trans (card_le_univ _))
    _ = upper d K R A γ α n := by unfold D E upper;field_simp;ring
end
end StarSum
namespace StarSum
open Finset StarFair StarClock StarState StarLocal StarFive StarConvert
open scoped Classical
noncomputable section
variable {H I : Type} [Fintype H] {k l d K R q : ℕ} {p : ℕ → ℕ} {f : ℕ → Fin k}
def exponent (g α h : ℝ) := g^2*α^2/(2*h^2)
structure Numeric (d K R : ℕ) (β γ α g C n : ℝ) : Prop where
  kp : 0 < K
  size : 4 ≤ α*n
  rounding : 2 ≤ γ*(α*n)
  small : width d K^2*scale β ≤ α*n
  drift : upper d K R (scale β) γ α n ≤ 3*g
  tail : 12*C < exponent g α (width d K)^3*n
end
end StarSum
namespace StarSum
open Finset StarFair StarClock StarState StarLocal StarFive StarConvert
open scoped Classical
noncomputable section
variable {H I : Type} [Fintype H] {k l d K R q : ℕ} {p : ℕ → ℕ} {f : ℕ → Fin k}
open StarHost
theorem mask (W T : Finset H) (wp : 0 < W.card) :
    |frac W T - frac univ T| ≤ (size H-W.card)/size H := by
  have w : 0 < (W.card:ℝ) := by exact_mod_cast wp
  have m : (W.card:ℝ) ≤ size H := by exact_mod_cast card_le_univ W
  have n := w.trans_le m
  have a : ((W ∩ T).card:ℝ) ≤ W.card := by exact_mod_cast card_le_card inter_subset_left
  have b : ((W ∩ T).card:ℝ) ≤ T.card := by exact_mod_cast card_le_card inter_subset_right
  have c : (W.card:ℝ)+T.card ≤ size H + (W ∩ T).card := by
    exact_mod_cast (show W.card+T.card ≤ Fintype.card H+(W ∩ T).card by
      rw [← card_union_add_card_inter];exact Nat.add_le_add_right (card_le_univ _) _)
  unfold frac
  rw [univ_inter,card_univ]
  change |((W ∩ T).card:ℝ)/W.card-T.card/size H| ≤ _
  rw [show ((W ∩ T).card:ℝ)/W.card-T.card/size H =
    (((W ∩ T).card:ℝ)*size H-T.card*W.card)/(W.card*size H) by field_simp,
    abs_div,abs_of_pos (mul_pos w n),div_le_div_iff₀ (mul_pos w n) n]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ n.le
  rw [abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_right c w.le,
      mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α := ℝ) (W ∩ T).card)]
  linarith [mul_le_mul_of_nonneg_right a (sub_nonneg.mpr m),mul_le_mul_of_nonneg_right b w.le]
structure Regime (β γ α g u D : ℝ) : Prop where
  bp : 0 < β
  gp : 0 < γ
  gu : γ ≤ 1
  ap : 0 < α
  gap : 0 < g
  low : β ≤ D-(u+5*g)
  flat : 4*(2*(u+5*g)/β) ≤ γ/2
variable [Fintype I] {β γ α g u D : ℝ}
end
end StarSum
namespace StarSum
open Finset StarFair StarClock StarState StarLocal StarFive StarConvert
open scoped Classical
noncomputable section
variable {H I : Type} [Fintype H] {k l d K R q : ℕ} {p : ℕ → ℕ} {f : ℕ → Fin k}
open StarHost
variable [Fintype I]
end
end StarSum
namespace StarFlow
open Finset StarTree StarLocal StarWalk StarHost StarRun StarStop StarPrefix
open scoped Classical
noncomputable section
variable {H S : Type} [Fintype H]
structure Piece (H : Type) where
  W : Finset H
  L : ℕ
  hl : 0 < L
  w : Window W
  hd : 0 < w.D
  o : Window.Order L
  v : W
  ρ : Law W
  bal : StarKernel.Plan w
  B : ℝ
  near : ∀ x, |ρ.p x - (StarKernel.U w).p x| ≤ B*(StarKernel.U w).p x
  cap : ∀ x, ρ.p x ≤ bal.r
  small : StarEdge.pairs L*bal.r < 1
namespace Piece
variable (b : Piece H)
def law := b.bal.sample b.o b.v b.ρ b.cap b.small
def ceiling := max 0 (rate (L := b.L) b.w + b.bal.fee b.o b.B)
def graph (a : Tape b.L b.W) (x : H) : Finset H :=
  univ.filter fun y => ∃ hx : x ∈ b.W, ∃ hy : y ∈ b.W,
    (⟨y,hy⟩ : b.W) ∈ b.w.N ⟨x,hx⟩ ∧
      ∃ i ∈ indices b.L, present b.o b.v ⟨x,hx⟩ ⟨y,hy⟩ i a
def proposal := push b.law b.graph
theorem marginal (x y : H) (ne : x ≠ y) :
    StarEdge.mass b.proposal.p (fun G => y ∈ G x) ≤
      if x ∈ b.W ∧ y ∈ b.W then b.ceiling else 0 := by
  rw [mass_mean,proposal,pushmean,← mass_mean]
  by_cases h : x ∈ b.W ∧ y ∈ b.W
  · rw [if_pos h]
    let u : b.W := ⟨x,h.1⟩
    let z : b.W := ⟨y,h.2⟩
    by_cases e : z ∈ b.w.N u
    · have r := (abs_le.mp (b.bal.anchored b.o b.v b.ρ b.cap b.small b.B b.near b.hd b.hl u z
        (fun eq => ne (congrArg Subtype.val eq)) e)).2
      refine le_trans (StarEdge.mono b.law.pos ?_) (le_trans
        (sub_le_iff_le_add.mp r) ?_)
      · intro a ha
        obtain ⟨_,_,_,t⟩ := (mem_filter.mp ha).2
        exact t
      · rw [add_comm]; exact le_max_right _ _
    · have no (a : Tape b.L b.W) : y ∉ b.graph a x := by
        intro ha
        obtain ⟨_,_,t,_⟩ := (mem_filter.mp ha).2
        exact e t
      simp [StarEdge.mass,no,ceiling]
  · have no (a : Tape b.L b.W) : y ∉ b.graph a x := by
      intro ha
      obtain ⟨hx,hy,_⟩ := (mem_filter.mp ha).2
      exact h ⟨hx,hy⟩
    simp [StarEdge.mass,no,h]
end Piece
def pieceOf {W : S → Finset H} {s : S} (m : StarFair.Move W s)
    (hl : 0 < m.L) (hd : 0 < m.w.D) : Piece H :=
  ⟨W s,m.L,hl,m.w,hd,m.o,m.v,m.ρ,m.bal,m.B,m.start,m.cap,m.small⟩
end
end StarFlow
namespace StarFlow
open StarRun StarLocal StarHost StarWalk StarStop StarPairs Finset
open scoped Classical
noncomputable section
variable {S H : Type} [Fintype S] {W : S → Finset H} {s : S} (m : StarFair.Move W s)
theorem shrinks (t : S) (h : 0 < m.step.p t) : W t ⊆ W s := by
  obtain ⟨a,ha,rfl⟩ := preimage m.q m.next t h
  rw [m.free a ha,erase_eq]
  exact sdiff_subset
omit [Fintype S] in
theorem avoids (x : W s) (a : Tape m.L (W s)) (ha : 0 < m.q.p a) :
    x.val ∈ W (m.next a) ↔ x ∉ used a := by
  rw [m.free a ha,erase_eq,mem_sdiff,and_iff_right x.property]
  apply not_congr
  constructor
  · intro h
    obtain ⟨u,hu,e⟩ := mem_image.mp h
    have id : u = x := Subtype.ext e
    exact id ▸ hu
  intro h
  exact mem_image.mpr ⟨x,h,rfl⟩
theorem stays (x y : W s) (ne : x ≠ y) :
    |StarEdge.mass m.step.p (fun t => x.val ∈ W t ∧ y.val ∈ W t) -
      ((size (W s)-m.L)/size (W s))^2| ≤
      2*m.bal.bill m.o m.B + max ((m.L : ℝ)^2*m.bal.r^2/(1-StarEdge.pairs m.L*m.bal.r))
      ((m.L*(1/size (W s)))^2) := by
  have eq : StarEdge.mass m.step.p (fun t => x.val ∈ W t ∧ y.val ∈ W t) =
      StarEdge.mass m.q.p (fun a => x ∉ used a ∧ y ∉ used a) := by
    rw [mass_mean,mass_mean,StarFair.Move.step,pushmean]
    apply sum_congr rfl
    intro a _
    rcases (m.q.pos a).eq_or_lt with h|h
    · rw [← h,zero_mul,zero_mul]
    simp only [avoids m x a h,avoids m y a h]
    by_cases z : x ∉ used a ∧ y ∉ used a <;> simp [z]
  rw [eq]
  exact m.bal.retention m.o m.v m.ρ m.cap m.small m.B m.start x y ne
end
end StarFlow
namespace StarFlow
open Finset StarWalk StarHost StarRun StarStop StarLocal StarPrefix
open scoped Classical
noncomputable section
variable {S H I : Type} [Fintype S] {W : S → Finset H} {s : S}
def risk (m : StarFair.Move W s) :=
  2*m.bal.bill m.o m.B + max ((m.L : ℝ)^2*m.bal.r^2/(1-StarEdge.pairs m.L*m.bal.r))
    ((m.L*(1/size (W s)))^2)
def overhead (m : StarFair.Move W s) :=
  risk m * (size (W s) / (size (W s)-m.L))^2
def area (W : S → Finset H) (x y : H) (t : S) :=
  if x ∈ W t ∧ y ∈ W t then 1/(size (W t))^2 else 0
theorem count (m : StarFair.Move W s) (t : S) (h : 0 < m.step.p t) :
    size (W t) = size (W s) - m.L := by
  obtain ⟨a,ha,rfl⟩ := preimage m.q m.next t h
  have inj := (m.bal.support m.o m.v m.ρ m.cap m.small a ha).1
  rw [m.free a ha]
  simp only [size,Fintype.card_coe]
  rw [StarHost.erase,card_image_of_injective _ Subtype.val_injective]
  simpa only [size,Fintype.card_coe] using (StarLocal.deletion m.v univ a inj).1
theorem oneMove (m : StarFair.Move W s) (x y : H) (ne : x ≠ y) :
    mean m.step (area W x y) ≤ area W x y s * (1+overhead m) := by
  let q := size (W s) - m.L
  have hq : 0 < q := sub_pos.mpr m.spare
  have hm := m.w.pos
  have eq : mean m.step (area W x y) =
      StarEdge.mass m.step.p (fun t => x ∈ W t ∧ y ∈ W t) * (1/q^2) := by
    unfold mean StarEdge.mass
    rw [sum_mul]
    refine sum_congr rfl fun t _ => ?_
    rcases (m.step.pos t).eq_or_lt with h|h
    · simp [← h]
    by_cases e : x ∈ W t ∧ y ∈ W t <;> simp [area,e,count m t h,q]
  by_cases a : x ∈ W s ∧ y ∈ W s
  · let u : W s := ⟨x,a.1⟩
    let v : W s := ⟨y,a.2⟩
    have e : StarEdge.mass m.step.p (fun t => x ∈ W t ∧ y ∈ W t) -
        (q/size (W s))^2 ≤ risk m :=
      (abs_le.mp (stays m u v (fun h => ne (congrArg Subtype.val h)))).2
    rw [eq,area,if_pos a]
    refine le_trans (mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mp e)
      (by positivity : 0 ≤ 1/q^2)) ?_
    change _ ≤ 1 / size (W s)^2 * (1+risk m*(size (W s)/q)^2)
    apply le_of_eq
    field_simp
    ring
  · rw [area,if_neg a,zero_mul]
    apply le_of_eq
    apply sum_eq_zero
    intro t _
    rcases (m.step.pos t).eq_or_lt with h|h
    · rw [← h,zero_mul]
    have no : ¬(x ∈ W t ∧ y ∈ W t) := fun z =>
      a ⟨shrinks m t h z.1,shrinks m t h z.2⟩
    simp [area,no]
def credit (W : S → Finset H) (x y : H) (B : S → ℝ) (s : S) :=
  area W x y s / Real.exp (B s)
theorem pay (m : StarFair.Move W s) (x y : H) (ne : x ≠ y) (B : S → ℝ)
    (budget : ∀ t, 0 < m.step.p t → overhead m ≤ B t - B s) :
    mean m.step (credit W x y B) ≤ credit W x y B s := by
  have a : 0 ≤ area W x y s := by unfold area; split <;> positivity
  have b : mean m.step (area W x y) ≤ area W x y s * Real.exp (overhead m) :=
    (oneMove m x y ne).trans (mul_le_mul_of_nonneg_left
      (by rw [add_comm]; exact Real.add_one_le_exp _) a)
  calc
    _ ≤ mean m.step (area W x y) / Real.exp (B s + overhead m) := by
      simp only [mean,div_eq_mul_inv,sum_mul]
      apply sum_le_sum
      intro t _
      rcases (m.step.pos t).eq_or_lt with h|h
      · simp [← h]
      rw [mul_assoc,credit,div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ h.le
      have z : 0 ≤ area W x y t := by unfold area; split <;> positivity
      apply mul_le_mul_of_nonneg_left _ z
      simp only [← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos _) (Real.exp_le_exp.mpr (by linarith [budget t h]))
    _ ≤ _ := by
      rw [credit, Real.exp_add,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right b (Real.exp_pos (B s)).le]
variable (W : S → Finset H) (M : ℕ → (s : S) → Option (StarFair.Move W s))
  (Y : I → S → ℝ) (R : S → ℝ) (s₀ : S)
end
end StarFlow
namespace StarFlow
open Finset StarWalk StarRun StarLocal StarPrefix StarBatch
open scoped Classical
noncomputable section
variable {S H : Type} [Fintype S] [Fintype H]
abbrev Hist (S H : Type) := S × (H → Finset H)
structure Turn (W : S → Finset H) (s : S) where
  m : StarFair.Move W s
  hl : 0 < m.L
  hd : 0 < m.w.D
variable {W : S → Finset H} {s : S}
namespace Turn
variable (t : Turn W s)
def piece := pieceOf t.m t.hl t.hd
def toll := t.piece.ceiling * size (W s)^2
def draw : Law (Hist S H) :=
  push t.m.q (fun a => (t.m.next a,t.piece.graph a))
theorem forecast (x y : H) (ne : x ≠ y) :
    mean t.draw (fun z => if y ∈ z.2 x then 1 else 0) ≤
      area W x y s * t.toll := by
  have h := t.piece.marginal x y ne
  rw [mass_mean,Piece.proposal,pushmean] at h
  rw [draw,pushmean]
  have eq : mean t.m.q (fun a => if y ∈ t.piece.graph a x then 1 else 0) =
      mean t.piece.law (fun a => @ite ℝ (y ∈ t.piece.graph a x)
        (Classical.propDecidable _) 1 0) := by
    refine sum_congr rfl fun a _ => ?_
    by_cases hy : y ∈ t.piece.graph a x <;> simp [hy]; rfl
  refine le_trans eq.le (le_trans h ?_)
  change (if x ∈ W s ∧ y ∈ W s then t.piece.ceiling else 0) ≤ _
  rw [area,toll]
  split
  · have hpos := t.m.w.pos
    apply le_of_eq
    field_simp
  · simp
end Turn
def joinDraw (a b : Hist S H) : Hist S H := (b.1,fun x => a.2 x ∪ b.2 x)
def value (W : S → Finset H) (x y : H) (B Q : S → ℝ) (a : Hist S H) :=
  (if y ∈ a.2 x then (1:ℝ) else 0) + credit W x y B a.1 * Q a.1
structure Pays (t : Turn W s) (B Q : S → ℝ) : Prop where
  inc : ∀ u, 0 < t.m.step.p u → overhead t.m ≤ B u - B s
  debit : ∀ u, 0 < t.m.step.p u → Q u ≤ Q s - Real.exp (B s)*t.toll
omit [Fintype S] [Fintype H] in
theorem credit_nonneg (W : S → Finset H) (x y : H) (B : S → ℝ) (u : S) :
    0 ≤ credit W x y B u := by
  unfold credit area
  split <;> positivity
theorem localStep (t : Turn W s) (x y : H) (ne : x ≠ y) (B Q : S → ℝ)
    (pos : ∀ u, 0 ≤ Q u) (ok : Pays t B Q) (G : H → Finset H) :
    mean t.draw (fun z => value W x y B Q (joinDraw (s,G) z)) ≤
      value W x y B Q (s,G) := by
  let d := Q s - Real.exp (B s)*t.toll
  have h : mean t.m.step (fun u => credit W x y B u * Q u) ≤ credit W x y B s * d := by
    have hd : 0 ≤ d := by
      obtain ⟨u,h⟩ := StarStop.positive_term t.m.step.p (by rw [t.m.step.total]; norm_num)
      exact (pos u).trans (ok.debit u h)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (pay t.m x y ne B ok.inc) hd)
    unfold mean
    rw [sum_mul]
    refine sum_le_sum fun u _ => ?_
    rcases (t.m.step.pos u).eq_or_lt with h|h
    · simp [← h]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (ok.debit u h) (credit_nonneg W x y B u)) h.le
  have k : mean t.draw (fun z => credit W x y B z.1 * Q z.1) ≤ credit W x y B s * d := by
    rw [Turn.draw,pushmean]
    rw [StarFair.Move.step,pushmean] at h
    exact h
  let i : ℝ := if y ∈ G x then 1 else 0
  calc
    _ ≤ mean t.draw (fun z => i + (if y ∈ z.2 x then 1 else 0) +
        credit W x y B z.1 * Q z.1) := by
      apply upper
      intro z
      by_cases a : y ∈ G x <;> by_cases b : y ∈ z.2 x <;>
        simp [value,joinDraw,a,b,i]
    _ = i + mean t.draw (fun z => if y ∈ z.2 x then 1 else 0) +
        mean t.draw (fun z => credit W x y B z.1 * Q z.1) := by
      have a := mean_const t.draw i
      simp only [mean,mul_add,sum_add_distrib] at a ⊢
      rw [a]
    _ ≤ i + area W x y s * t.toll + credit W x y B s * d :=
      add_le_add (add_le_add le_rfl (t.forecast x y ne)) k
    _ = _ := by
      change _ = i + credit W x y B s * Q s
      unfold credit d
      field_simp
      ring
structure Plan (S H : Type) [Fintype S] where
  W : S → Finset H
  start : S
  turn : ℕ → (s : S) → Option (Turn W s)
  B : S → ℝ
  Q : S → ℝ
  pos : ∀ s, 0 ≤ Q s
  ok : ∀ j s t, turn j s = some t → Pays t B Q
namespace Plan
variable (p : Plan S H)
def K (j : ℕ) (a : Hist S H) : Law (Hist S H) :=
  match p.turn j a.1 with
  | none => pureLaw (a.1,fun _ => ∅)
  | some t => t.draw
def paths (n : ℕ) :=
  run (pureLaw (p.start,fun _ => ∅)) p.K (fun _ => joinDraw) n
theorem bound (x y : H) (ne : x ≠ y) (n : ℕ) :
    mean (p.paths n) (value p.W x y p.B p.Q) ≤
      credit p.W x y p.B p.start * p.Q p.start := by
  induction n with
  | zero => simp [paths,run,mean_pure,value]
  | succ n ih =>
    rw [paths,evolve]
    refine le_trans (upper _ _ _ ?_) ih
    rintro ⟨s,G⟩
    change mean (p.K n (s,G)) (fun z => value p.W x y p.B p.Q (joinDraw (s,G) z)) ≤ _
    cases h : p.turn n s with
    | none => simp [K,h,mean_pure,joinDraw,value]
    | some t =>
      simp only [K,h]
      exact localStep t x y ne p.B p.Q p.pos (p.ok n s t h) G
def price := (1 / size (p.W p.start)^2 / Real.exp (p.B p.start)) * p.Q p.start
theorem edge (x y : H) (ne : x ≠ y) (n : ℕ) :
    StarEdge.mass (p.paths n).p (fun z => y ∈ z.2 x) ≤
      if x ∈ p.W p.start ∧ y ∈ p.W p.start then p.price else 0 := by
  rw [mass_mean]
  refine le_trans (upper _ _ (value p.W x y p.B p.Q) ?_) ((p.bound x y ne n).trans ?_)
  · intro a
    have u := mul_nonneg (credit_nonneg p.W x y p.B a.1) (p.pos a.1)
    by_cases h : y ∈ a.2 x <;> simp [value,h,u]
  · unfold credit area price
    split <;> simp
end Plan
omit [Fintype S] [Fintype H] in
theorem tollFormula (t : Turn W s) :
    t.toll = max 0 (2*((t.m.L-1 : ℕ) : ℝ)/t.m.w.D +
      t.m.bal.fee t.m.o t.m.B * size (W s)^2) := by
  have hp := t.m.w.pos
  change max 0 (2*((t.m.L-1 : ℕ) : ℝ)/(t.m.w.D*size (W s)^2) +
    t.m.bal.fee t.m.o t.m.B) * size (W s)^2 = _
  rw [max_mul_of_nonneg _ _ (sq_nonneg _),zero_mul,add_mul,
      div_mul_eq_mul_div]
  congr 2
  rw [mul_div_mul_right _ _ (pow_ne_zero _ hp.ne')]
end
end StarFlow
namespace StarFlow
open StarWalk StarRun StarBatch StarLocal StarPrefix Finset
open scoped Classical
noncomputable section
variable {S H T : Type} [Fintype S] [Fintype H] [Fintype T] [Fintype (Equiv.Perm H)]
abbrev Family (S H T : Type) [Fintype S] := T → Equiv.Perm H → Plan S H
abbrev Sample (S H T : Type) := T → Hist S H
abbrev Z (S H T : Type) := Equiv.Perm H × Sample S H T
def kernel (p : Family S H T) (N : T → ℕ) (σ : Equiv.Perm H) :=
  independent fun t => (p t σ).paths (N t)
def unionAt (f : Sample S H T) (x : H) := StarPrefix.removed (fun t => (f t).2) x
structure Masked (p : Family S H T) (A : T → Finset H) (c : T → ℝ) : Prop where
  inside : ∀ t σ u, u ∈ (p t σ).W (p t σ).start → σ u ∈ A t
  cap : ∀ t σ, (p t σ).price ≤ c t
def loadPair (J : H → Finset H) (n : ℝ) (i : H × H) (z : Z S H T) :=
  (charge (J i.1 ∩ J i.2) (unionAt z.2 i.1) + charge (J i.1 ∩ J i.2) (unionAt z.2 i.2))/n
def centered (p : Family S H T) (N : T → ℕ) (J : H → Finset H)
    (n : ℝ) (i : H × H) (z : Z S H T) :=
  loadPair J n i z - mean (joint (kernel p N)) (loadPair J n i)
def extra (J : ℕ → H → Finset H) (z : ℕ → Z S H T) (u : H) (i : ℕ) : ℝ :=
  ((J i u \ unionAt (z i).2 u) \ J (i+1) u).card
end
end StarFlow
namespace StarFlow
open Finset StarWalk StarRun StarBatch StarLocal StarPrefix Real
open scoped Classical
noncomputable section
variable {S H : Type} [Fintype S] {W : S → Finset H} {s : S}
def marks (m : StarFair.Move W s) (L : Finset (Fin m.L)) (a : Tape m.L (W s)) (x : H) :=
  ∃ i ∈ L, (a i).val = x
def hazard (m : StarFair.Move W s) (L : Finset (Fin m.L)) :=
  (L.card : ℝ) * (m.bal.r / (1-StarEdge.pairs m.L*m.bal.r))
def slope := Real.exp 1 - 1
structure Recorder (p : Plan S H) where
  L : ℕ → (s : S) → (t : Turn p.W s) → Finset (Fin t.m.L)
  hits : H → S → ℝ
  spent : S → ℝ
  zero : ∀ x, hits x p.start - slope * spent p.start = 0
  step : ∀ j s t, p.turn j s = some t → ∀ a, 0 < t.m.q.p a → ∀ x,
    hits x (t.m.next a) - slope * spent (t.m.next a) ≤
      hits x s - slope * spent s +
      (if marks t.m (L j s t) a x then 1 else 0) - slope * hazard t.m (L j s t)
variable [Fintype H] (p : Plan S H) (r : Recorder p)
def score (x : H) (a : Hist S H) := exp (r.hits x a.1 - slope*r.spent a.1)
end
end StarFlow
namespace StarFlow
open StarWalk StarRun StarBatch StarLocal StarPrefix Finset
open scoped Classical
noncomputable section
variable {S H : Type} [Fintype S] [Fintype H] {b : ℕ}
theorem stepWitness {U V : Type} [Fintype U] [Fintype V] (p : Law U) (K : U → Law V)
    (F : U → V → U) (z : U) (hz : 0 < (advance p K F).p z) :
    ∃ s v, 0 < p.p s ∧ 0 < (K s).p v ∧ F s v = z := by
  unfold advance at hz
  obtain ⟨s,hs⟩ := StarStop.positive_term _ hz
  rcases (p.pos s).eq_or_lt with e|u
  · simp [← e] at hs
  obtain ⟨v,hv⟩ := StarStop.positive_term _ (pos_of_mul_pos_right hs u.le)
  by_cases h : F s v = z
  · exact ⟨s,v,u,by simpa [h] using hv,h⟩
  simp [h] at hv
def Avoid (p : Plan S H) (x y : H) :=
  ∀ j s t, p.turn j s = some t → ∀ hx : x ∈ p.W s, ∀ hy : y ∈ p.W s,
    (⟨y,hy⟩ : p.W s) ∉ t.m.w.N ⟨x,hx⟩
structure Serial (S H : Type) [Fintype S] (b : ℕ) where
  init : Hist S H
  tree : Equiv.Perm H → Fin b → Tape b (Hist S H) → Plan S H
  steps : Fin b → ℕ
  A : Fin b → Finset H
  c : Fin b → ℝ
  inside : ∀ σ i f x, x ∈ (tree σ i f).W (tree σ i f).start → σ x ∈ A i
  price : ∀ σ i f, (tree σ i f).price ≤ c i
namespace Serial
variable (q : Serial S H b)
def next (σ : Equiv.Perm H) (j : ℕ) (f : Tape b (Hist S H)) :=
  if h : j < b then (q.tree σ ⟨j,h⟩ f).paths (q.steps ⟨j,h⟩) else pureLaw q.init
def law (σ : Equiv.Perm H) := StarWalk.paths q.init (q.next σ) b
variable [Fintype (Equiv.Perm H)]
def rate := ∑ i, weight (q.A i) (q.A i) * q.c i
end Serial
end
end StarFlow
namespace StarFlow.Serial
open StarWalk StarBatch StarPrefix StarLocal StarHost StarStop Finset
open scoped Classical
noncomputable section
variable {S H : Type} [Fintype S] [Fintype H] [Fintype (Equiv.Perm H)] {b : ℕ}
def diff (q : Serial S H b) (J : H → Finset H) (n : ℝ) (i : H × H)
    (z : Z S H (Fin b)) := loadPair J n i z - mean (joint q.law) (loadPair J n i)
end
end StarFlow.Serial
namespace StarFlow.Serial
open StarWalk StarBatch StarPrefix StarLocal StarStop Finset Real
open scoped Classical
noncomputable section
variable {S H : Type} [Fintype S] [Fintype H] {b : ℕ}
structure Charges (q : Serial S H b) where
  val : Equiv.Perm H → ℕ → H → Hist S H → ℝ
  recd : ∀ σ i f, Recorder (q.tree σ i f)
  agree : ∀ σ i f x z,
    val σ i.val x z = (recd σ i f).hits x z.1 - slope*(recd σ i f).spent z.1
variable {q : Serial S H b} (a : Charges q)
def costTo (σ : Equiv.Perm H) (x : H) (n : ℕ) (f : Tape b (Hist S H)) :=
  ∑ j ∈ range n, a.val σ j x (read q.init j f)
variable [Fintype (Equiv.Perm H)]
variable {U I : Type} [Fintype U] [Fintype I]
    (P : ℕ → U → Serial S H b) (A : ∀ j s, Charges (P j s))
    (F : ℕ → U → Z S H (Fin b) → U) (Y : I → U → ℝ) (R : U → ℝ)
    (s₀ : U) (V : H → U → ℝ)
def outer (j : ℕ) (s : U) := joint (P j s).law
def Tracks (A : ∀ j s, Charges (P j s)) (n : ℕ) :=
  ∀ j < n, ∀ s, ¬bad Y R s → ∀ x z, 0 < (outer P j s).p z →
    V x (F j s z) - V x s ≤ costTo (A j s) z.1 x b z.2
end
end StarFlow.Serial
namespace StarFlow
open StarWalk StarRun StarBatch StarPrefix StarLocal StarTree Finset Real
open scoped Classical
noncomputable section
variable {S H : Type} {W : S → Finset H} {s : S}
variable [Fintype S]
structure Schedule (S H : Type) [Fintype S] where
  W : S → Finset H
  start : S
  turn : ℕ → (s : S) → Option (Turn W s)
  clock : S → ℕ
  len : ℕ
  r : ℕ → ℝ
  c : ℕ → ℝ
  rp : ∀ i, 0 ≤ r i
  cp : ∀ i, 0 ≤ c i
  zero : clock start = 0
  endAt : ∀ u, clock u ≤ len
  progress : ∀ j s t, turn j s = some t → ∀ u, 0 < t.m.step.p u →
      clock u = clock s + 1
  riskCap : ∀ j s t, turn j s = some t → overhead t.m ≤ r (clock s)
  costCap : ∀ j s t, turn j s = some t → t.toll ≤ c (clock s)
namespace Schedule
variable (a : Schedule S H)
def burn (u : S) := ∑ i ∈ range (a.clock u), a.r i
def factor := exp (∑ i ∈ range a.len, a.r i)
def left (u : S) :=
  a.factor * ((∑ i ∈ range a.len, a.c i) - ∑ i ∈ range (a.clock u), a.c i)
def plan : Plan S H where
  W := a.W
  start := a.start
  turn := a.turn
  B := a.burn
  Q := a.left
  pos u := mul_nonneg (exp_pos _).le (sub_nonneg.mpr
    (sum_le_sum_of_subset_of_nonneg (range_mono (a.endAt u)) (fun i _ _ => a.cp i)))
  ok j s t eq := by
    constructor
    · intro u hu
      rw [burn,burn,a.progress j s t eq u hu,sum_range_succ,add_sub_cancel_left]
      exact a.riskCap j s t eq
    · intro u hu
      have h : exp (a.burn s) ≤ a.factor :=
        exp_le_exp.mpr (sum_le_sum_of_subset_of_nonneg (range_mono (a.endAt s))
          (fun i _ _ => a.rp i))
      have le := mul_le_mul_of_nonneg_left (a.costCap j s t eq) (exp_pos (a.burn s)).le
      have v := le.trans (mul_le_mul_of_nonneg_right h (a.cp (a.clock s)))
      rw [left,left,a.progress j s t eq u hu,sum_range_succ]
      linarith
theorem exactPrice : a.plan.price =
    a.factor * (∑ i ∈ range a.len, a.c i) / size (a.W a.start)^2 := by
  simp only [Plan.price,plan,burn,left,a.zero,range_zero,sum_empty,exp_zero,div_one,sub_zero]
  rw [mul_comm,one_div,← div_eq_mul_inv]
  rfl
end Schedule
end
end StarFlow
namespace StarFlow
open StarRates StarLocal Finset StarWalk Real StarStop
open scoped Classical
noncomputable section
variable {S H : Type} {W : S → Finset H} {s : S}
theorem localCost (z : Turn W s) (D F : ℝ) (dp : 0 < D) (low : D ≤ z.m.w.D)
    (feeCap : z.m.bal.fee z.m.o z.m.B * size (W s)^2 ≤ F) (fp : 0 ≤ F) :
    z.toll ≤ costRate D z.m.L F := by
  rw [tollFormula]
  unfold costRate
  exact max_le (by positivity) (add_le_add (div_le_div_of_nonneg_left (by positivity) dp low) feeCap)
variable {U S H : Type} [Fintype U] [Fintype S] [Fintype H] [Nonempty H]
    [Fintype (Equiv.Perm H)] {b : ℕ}
    (P : ℕ → U → Serial S H b) (A : ∀ j s, Serial.Charges (P j s))
    (F : ℕ → U → Z S H (Fin b) → U) (s₀ : U) (V : H → U → ℝ)
end
end StarFlow
namespace StarRunE
open StarFlow StarWalk StarStop StarState StarClock Finset StarFair StarLocal
open scoped Classical
noncomputable section
variable {H I : Type} [Fintype H] {k : ℕ} {p : Book H k} {T : I → Finset H} (b : Budget p T)
def go (j : ℕ) (s : State k H) : Option (Turn pool s) :=
  if h : b.Good j s then
    some ⟨turn h.1 h.2.1 (b.cell h).choose,p.active _ h.1,(b.cell h).choose.dp⟩ else none
def cap (j : ℕ) (F : ∀ s : State k H, Turn pool s → ℝ) : ℝ :=
  max 0 (univ.sup' (show (univ : Finset (State k H)).Nonempty from ⟨p.start,mem_univ _⟩)
    fun s => ((go b j s).map (F s)).getD 0)
theorem atCap (j : ℕ) (s : State k H) (t : Turn pool s) (e : go b j s = some t)
    (F : ∀ s : State k H, Turn pool s → ℝ) : F s t ≤ cap b j F := by
  have q := le_sup' (fun u => ((go b j u).map (F u)).getD 0) (mem_univ s)
  simp only [e,Option.map_some,Option.getD_some] at q
  exact q.trans (le_max_right _ _)
theorem clock {j : ℕ} {s : State k H} {t : Turn pool s} (e : go b j s = some t) :
    s.1.val = j ∧ j < p.len ∧ ∀ u, 0 < t.m.step.p u → u.1.val = j+1 := by
  unfold go at e
  split at e
  · rename_i h
    cases e
    refine ⟨h.2.1.1,h.1,fun u hu => ?_⟩
    obtain ⟨x,_,rfl⟩ := StarRun.preimage _ _ _ hu
    exact congrArg Nat.succ h.2.1.1
  contradiction
def sched : Schedule (State k H) H where
  W := pool
  start := p.start
  turn := go b
  clock := fun s => min s.1.val p.len
  len := p.len
  r := fun j => cap b j (fun _ t => overhead t.m)
  c := fun j => cap b j (fun _ t => t.toll)
  rp := fun _ => le_max_left _ _
  cp := fun _ => le_max_left _ _
  zero := by simp [p.zero]
  endAt := fun _ => min_le_right _ _
  progress := by
    intro j s t e u hu
    obtain ⟨a,d,f⟩ := clock b e
    rw [f _ hu,a];omega
  riskCap := by
    intro j s t e
    obtain ⟨a,d,_⟩ := clock b e
    rw [a,min_eq_left d.le]
    exact atCap b j s t e (fun _ t => overhead t.m)
  costCap := by
    intro j s t e
    obtain ⟨a,d,_⟩ := clock b e
    rw [a,min_eq_left d.le]
    exact atCap b j s t e (fun _ t => t.toll)
def law (j : ℕ) := (sched b).plan.paths j
theorem project (n : ℕ) (f : State k H → ℝ) :
    mean (law b n) (fun x => f x.1) =
    mean (stopped (process pool b.chooseMove) put b.Y b.radius p.start n) f := by
  induction n generalizing f with
  | zero => simp [law,Plan.paths,stopped,run,mean_pure,sched,Schedule.plan]
  | succ n ih =>
    unfold law Plan.paths stopped
    rw [evolve,evolve]
    refine Eq.trans ?_ (ih _)
    refine sum_congr rfl ?_
    rintro ⟨s,G⟩ _
    apply congrArg (_ * ·)
    change mean ((sched b).plan.K n (s,G)) (fun z => f z.1) =
      mean (process pool b.chooseMove n s) (fun v => f (stop b.Y b.radius put n s v))
    by_cases hg : b.Good n s
    · have e := hg.2.2
      simp only [Plan.K,Schedule.plan,sched,go,process,Budget.chooseMove,dif_pos hg,
        Turn.draw,Move.step,StarRun.pushmean,stop,if_neg e,put]
      exact StarRun.pushmean _ _ _
    · simp only [Plan.K,Schedule.plan,sched,go,process,Budget.chooseMove,dif_neg hg,mean_pure]
      unfold stop
      split <;> rfl
def fail (x : Hist (State k H) H) := bad b.Y b.radius x.1
variable [Fintype I]
def loss := (Fintype.card (Tests H I):ℝ)*(2*Real.exp (-(b.gap^2)/(2*p.len*b.c^2)))
open StarEdge
theorem failure (hp : 0 < p.len) : mass (law b p.len).p (fail b) ≤ loss b := by
  have ctl := StarFair.control pool (sets p T) b.ref b.radius b.chooseMove b.c p.len b.cp.le
    (fun _ _ _ _ _ h => ⟨(b.live h).1,fun x hx => ((b.live h).2 x hx).1⟩)
  have hs : ∀ i, |b.Y i p.start| + b.gap ≤ b.radius p.start := by
    intro i;unfold Budget.radius; rw [p.zero];exact b.start i
  have safe : ¬bad b.Y b.radius p.start := fun ⟨i,hi⟩ => by linarith [hs i,b.margin]
  rw [mass_mean]
  unfold fail
  rw [project b _ (fun s => if bad b.Y b.radius s then 1 else 0),← mass_mean,
    first_exit,if_neg safe,zero_add]
  exact stopped_bound _ _ _ _ _ _ _ _ b.cp b.margin hp ctl hs
theorem survive (hp : 0 < p.len) :
    1-loss b ≤ mass (law b p.len).p (fun x => ¬ fail b x) := by
  have t := split_mass (law b p.len).p (fail b) (fun _ => True)
  simp only [true_and,show mass (law b p.len).p (fun _ => True) = 1 by
    simp [mass,(law b p.len).total]] at t
  linarith [failure b hp]
variable (hp : 0 < p.len) (small : loss b < 1)
def realLaw := reject (law b p.len) (fail b) ((sub_pos.mpr small).trans_le (survive b hp))
end
end StarRunE
namespace StarBud
open StarFive Finset
open scoped Classical
noncomputable section
variable {k d m : ℕ} {G : SimpleGraph (Fin k)} {B : Finset (Fin k)}
theorem rooted (t : G.IsTree) (lk : Linked G B) (x : Fin k) (hx : x ∈ B)
    (hm : 0 < m) (le : m ≤ B.card) : ∃ f p, f 0 = x ∧ Listing G B m f p := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases z : m = 0
    · subst m
      refine ⟨fun _ => x,fun _ => 0,rfl,?_,?_,?_,?_⟩
      · simpa using hx
      · simp [Linked]
      · intro i hi j hj _
        simp only [mem_coe,mem_range] at hi hj
        omega
      · intro j hj h; omega
    obtain ⟨f,p,r,u⟩ := ih (by omega) (by omega)
    let S := (range m).image f
    have sz : S.card = m := (card_image_of_injOn u.inj).trans (card_range m)
    obtain ⟨x,hx,y,hy,e⟩ := within lk
      (show S.Nonempty from card_pos.mp (by omega)) u.sub (by intro eq; rw [eq] at sz; omega)
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨yb,ys⟩ := mem_sdiff.mp hy
    let g := Function.update f m y
    have old (i) (hi : i < m) : g i = f i := Function.update_of_ne hi.ne _ _
    have new : g m = y := Function.update_self _ _ _
    have eq : (range (m+1)).image g = insert y S := by
      rw [range_add_one,image_insert,new]
      exact congrArg (insert y) (image_congr fun i hi => old i (mem_range.mp hi))
    refine ⟨g,Function.update p m a,(old 0 (by omega)).trans r,?_,?_,?_,?_⟩
    · rw [eq]; exact insert_subset yb u.sub
    · rw [eq]; exact link_step u.conn (mem_image_of_mem _ ha) e
    · apply injOn_of_card_image_eq
      rw [eq,card_insert_of_notMem ys,sz,card_range]
    intro j hj pos
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · rw [Function.update_self,new]
      refine ⟨mem_range.mp ha,fun i hi => ?_⟩
      rw [old _ hi]
      exact ⟨fun adj => u.inj (mem_range.mpr hi) ha
        (unique_old t u.conn (mem_image_of_mem _ ha) ys e _ (mem_image_of_mem _ (mem_range.mpr hi)) adj),
        fun b => b.symm ▸ e⟩
    rw [Function.update_of_ne lt.ne,old _ lt]
    obtain ⟨b,c⟩ := u.parent j lt pos
    refine ⟨b,fun i hi => ?_⟩
    rw [old _ (hi.trans lt)]
    exact c i hi
structure Levels (G : SimpleGraph (Fin k)) (x : Fin k) where
  l : Fin k → ℕ
  start : l x = 0
  grad : ∀ u v, G.Adj u v → l u + 1 = l v ∨ l v + 1 = l u
  down : ∀ u, 0 < l u → ∃ a, G.Adj u a ∧ l a + 1 = l u ∧
    ∀ v, G.Adj u v → l v + 1 = l u → v = a
  tall : ∃ u, 7 ≤ l u
theorem levels (t : G.IsTree) (deg : G.maxDegree ≤ d)
    (big : (d+1)^7 < k) (x : Fin k) : Nonempty (Levels G x) := by
  have lk : Linked G univ := by
    intro H h i _ j _
    exact (t.connected.preconnected i j).mono (show G ≤ H from
      fun i j e => h i (mem_univ _) j (mem_univ _) e)
  obtain ⟨f,p,r,u⟩ := rooted t lk x (mem_univ _) (m := k) (by omega) (by simp)
  have full : (range k).image f = univ :=
    eq_of_subset_of_card_le u.sub (by rw [card_image_of_injOn u.inj];simp)
  have all (a : Fin k) : ∃ i, i < k ∧ f i = a := by
    simpa [mem_image] using (show a ∈ (range k).image f by rw [full];simp)
  choose g hg fg using all
  have inv (i : ℕ) (hi : i < k) : g (f i) = i :=
    u.inj (mem_range.mpr (hg _)) (mem_range.mpr hi) (fg _)
  let l := fun a => height p (g a)
  have lf (i : ℕ) (hi : i < k) : l (f i) = height p i := by simp [l,inv i hi]
  have zero : height p 0 = 0 := by rw [height];simp
  have step (i : ℕ) (hi : i < k) (h : 0 < i) :
      p i < i ∧ height p i = height p (p i)+1 := by
    have z := (u.parent i hi h).1
    exact ⟨z,by rw [height,dif_pos z]⟩
  have dir (a b : Fin k) (e : G.Adj a b) (o : g a < g b) :
      g a = p (g b) ∧ l a + 1 = l b := by
    have z := ((u.parent _ (hg b) (by omega)).2 _ o).mp (by rwa [fg,fg])
    exact ⟨z,by unfold l;rw [z];exact (step _ (hg b) (by omega)).2.symm⟩
  have diff (a b : Fin k) (e : G.Adj a b) : g a ≠ g b :=
    fun z => e.ne (by rw [← fg a,z,fg])
  refine ⟨l,by rw [← r,lf 0 (by omega),zero],?_,?_,?_⟩
  · intro a b e
    rcases lt_or_gt_of_ne (diff a b e) with h|h
    · exact Or.inl (dir a b e h).2
    exact Or.inr (dir b a e.symm h).2
  · intro a ha
    have pos : 0 < g a := Nat.pos_of_ne_zero fun h => by simp [l,h,zero] at ha
    obtain ⟨s,w⟩ := step _ (hg a) pos
    refine ⟨f (p (g a)),?_,by rw [lf _ (s.trans (hg a))];exact w.symm,?_⟩
    · have e := ((u.parent _ (hg a) pos).2 _ s).mpr rfl
      rwa [fg,SimpleGraph.adj_comm] at e
    intro b e hb
    rcases lt_or_gt_of_ne (diff a b e) with h|h
    · have := (dir a b e h).2;omega
    rw [← (dir b a e.symm h).1,fg]
  · by_contra! h
    have z := StarCut.shallow (r := 0) (p := p) (height p)
      (fun i hi nz => by
        obtain ⟨a,b⟩ := step i (mem_range.mp hi) (by omega)
        exact ⟨mem_range.mpr (a.trans (mem_range.mp hi)),a,b⟩) (u.degree deg) 7
    rw [filter_true_of_mem (fun i hi => by rw [← lf i (mem_range.mp hi)];exact h _),card_range] at z
    omega
end
end StarBud
namespace StarBud
open StarFive Finset
open scoped Classical
noncomputable section
variable {k d m : ℕ} {G : SimpleGraph (Fin k)} {B : Finset (Fin k)}
structure Bud (G : SimpleGraph (Fin k)) (c a : Fin k) : Prop where
  base : G.Adj c a
  rich : ∃ y, G.Adj c y ∧ y ≠ a
  leaf : ∀ y, G.Adj c y → y ≠ a → ∀ z, G.Adj y z → z = c
variable {x c a : Fin k}
def leaves (G : SimpleGraph (Fin k)) (c a : Fin k) := (G.neighborFinset c).erase a
def cut (G : SimpleGraph (Fin k)) (c a : Fin k) := insert c (leaves G c a)
theorem mem {i : Fin k} : i ∈ leaves G c a ↔ i ≠ a ∧ G.Adj c i := by
  simp [leaves]
theorem Bud.size (b : Bud G c a) (deg : G.maxDegree ≤ d) :
    ∃ h ≤ d, (leaves G c a).card = h+1 ∧ (cut G c a).card = h+2 ∧ h+2 ≤ d+1 := by
  obtain ⟨y,e,ne⟩ := b.rich
  have hp := card_pos.mpr (show (leaves G c a).Nonempty from ⟨y,mem.mpr ⟨ne,e⟩⟩)
  have he : (leaves G c a).card + 1 = G.degree c := by
    rw [leaves,card_erase_add_one ((G.mem_neighborFinset _ _).mpr b.base),G.card_neighborFinset_eq_degree]
  have hl := (G.degree_le_maxDegree c).trans deg
  have out : c ∉ leaves G c a := fun h => (mem.mp h).2.ne rfl
  rw [cut,card_insert_of_notMem out]
  exact ⟨(leaves G c a).card-1,by omega,by omega,by omega,by omega⟩
theorem Bud.boundary (b : Bud G c a) {i j : Fin k} (hi : i ∈ cut G c a) (hj : j ∉ cut G c a) :
    G.Adj i j ↔ i = c ∧ j = a := by
  constructor
  · intro e
    rcases mem_insert.mp hi with h|h
    · subst i
      exact ⟨rfl,by_contra fun ne => hj (mem_insert_of_mem (mem.mpr ⟨ne,e⟩))⟩
    obtain ⟨z,y⟩ := mem.mp h
    exact False.elim (hj (mem_insert.mpr (Or.inl (b.leaf _ y z j e))))
  rintro ⟨rfl,rfl⟩
  exact b.base
theorem Bud.remove (b : Bud G c a) (link : Linked G B) :
    Linked G (B \ cut G c a) := by
  intro H sub i hi j hj
  let f := fun y => if y ∈ cut G c a then a else y
  have lift (s) (hs : s ∈ B) (v) (hv : v ∈ B) (e : G.Adj s v) :
      H.Reachable (f s) (f v) := by
    by_cases u : s ∈ cut G c a
    · by_cases w : v ∈ cut G c a
      · simp [f,u,w]
      simp [f,u,((b.boundary u w).mp e).2]
    by_cases w : v ∈ cut G c a
    · simp [f,w,((b.boundary w u).mp e.symm).2]
    simp only [f,if_neg u,if_neg w]
    exact (sub _ (mem_sdiff.mpr ⟨hs,u⟩) _ (mem_sdiff.mpr ⟨hv,w⟩) e).reachable
  let J : SimpleGraph (Fin k) := SimpleGraph.mk (fun x y => x ≠ y ∧ H.Reachable (f x) (f y))
    (by constructor;intro x y h;exact ⟨h.1.symm,h.2.symm⟩) (by constructor;intro x;exact fun h => h.1 rfl)
  have tr {v w} (p : J.Walk v w) : H.Reachable (f v) (f w) := by
    induction p with
    | nil => exact .rfl
    | cons e _ ih => exact e.2.trans ih
  obtain ⟨p⟩ := link J (fun s hs v hv e => ⟨e.ne,lift s hs v hv e⟩)
    i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1
  simpa [f,(mem_sdiff.mp hi).2,(mem_sdiff.mp hj).2] using tr p
end
end StarBud
namespace StarBud
open StarFive Finset
open scoped Classical
noncomputable section
variable {k d m : ℕ} {G : SimpleGraph (Fin k)} {B : Finset (Fin k)}
theorem wholeLink (t : G.IsTree) : Linked G univ := by
  intro H h i _ j _
  exact (t.connected.preconnected i j).mono (show G ≤ H from
    fun i j e => h i (mem_univ _) j (mem_univ _) e)
theorem Bud.internal {c a : Fin k} (b : Bud G c a)
    {i j : Fin k} (hi : i ∈ cut G c a) (hj : j ∈ cut G c a) :
    G.Adj i j ↔ (i = c ∧ j ∈ leaves G c a) ∨ (j = c ∧ i ∈ leaves G c a) := by
  constructor
  · intro e
    rcases mem_insert.mp hi with h|h
    · subst i
      exact Or.inl ⟨rfl,(mem_insert.mp hj).resolve_left e.ne.symm⟩
    exact Or.inr ⟨b.leaf _ (mem.mp h).2 (mem.mp h).1 _ e,h⟩
  rintro (⟨rfl,h⟩|⟨rfl,h⟩)
  · exact (mem.mp h).2
  exact (mem.mp h).2.symm
end
end StarBud
namespace StarBud
open StarFive Finset
open scoped Classical
noncomputable section
variable {k d m : ℕ} {G : SimpleGraph (Fin k)} {B : Finset (Fin k)}
variable {H : Type} {J : H → Finset H} {W : Finset H}
structure Placed (G : SimpleGraph (Fin k)) (B : Finset (Fin k)) (J : H → Finset H)
    (W : Finset H) (g : Fin k → H) : Prop where
  inj : Set.InjOn g ↑B
  inside : ∀ x ∈ B, g x ∈ W
  edges : ∀ x ∈ B, ∀ y ∈ B, G.Adj x y → g y ∈ J (g x)
end
end StarBud
namespace StarBud
open StarFive Finset
open scoped Classical
noncomputable section
variable {k d m : ℕ} {G : SimpleGraph (Fin k)} {B : Finset (Fin k)}
variable {H : Type} {J : H → Finset H} {W : Finset H}
end
end StarBud
namespace StarSupply
open Finset SimpleGraph StarEarly
open scoped Classical
noncomputable section
variable {n : ℕ}
theorem shortOwners (S : Finset ℕ) (sub : S ⊆ Icc 2 n) (many : 7*n/8 ≤ S.card)
    (hn : 64 ≤ n) (m : ℕ) (hm : m ≤ n/8) :
    ∃ o : ℕ → S,
      (∀ i, n/32 ≤ (o i).val ∧ (o i).val ≤ 2*n/3 ∧ (o i).val ∉ front S n m) ∧
      (∀ i j, i < j → j < n-1 → o i = o j → j = i + (n/2+1)) ∧
      ∀ x, ((range (n-1)).filter (fun i => o i = x)).card ≤ 2 := by
  let A := Icc (n/32) (2*n/3)
  let O := S ∩ A
  have c : (S ∪ A).card ≤ (Icc 2 n).card := by
    apply card_le_card
    refine union_subset sub ?_
    intro i hi
    rw [mem_Icc] at hi ⊢
    omega
  have e := card_union_add_card_inter S A
  have enough : n/2+1 ≤ O.card := by
    unfold O
    rw [Nat.card_Icc] at c
    unfold A at e c ⊢
    rw [Nat.card_Icc] at e
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (n/2+1)) (β := O)
    (by simpa using enough)
  let id' (i : ℕ) : Fin (n/2+1) :=
    ⟨if i < n/2+1 then i else if i < n then i-(n/2+1) else 0,by split_ifs <;> omega⟩
  let o (i : ℕ) : S := ⟨(f (id' i)).val,(mem_inter.mp (f (id' i)).property).1⟩
  have same (i j : ℕ) (h : o i = o j) : (id' i).val = (id' j).val :=
    congrArg Fin.val (f.injective (Subtype.ext (congrArg (fun z : S => z.val) h)))
  refine ⟨o,?_,?_,?_⟩
  · intro i
    have h := mem_Icc.mp (mem_inter.mp (f (id' i)).property).2
    change n/32 ≤ (o i).val ∧ (o i).val ≤ 2*n/3 at h
    simp only [front,mem_filter]
    omega
  · intro i j hi hj eq
    have h := same i j eq
    simp only [id'] at h
    split_ifs at h <;> omega
  intro x
  let F := (range (n-1)).filter (fun i => o i = x)
  by_cases ne : F.Nonempty
  · obtain ⟨i,hi⟩ := ne
    have sub' : F ⊆ {(id' i).val,(id' i).val+(n/2+1)} := by
      intro j hj
      have l := mem_range.mp (mem_filter.mp hj).1
      have h := same i j ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
      rw [mem_insert,mem_singleton,h]
      simp only [id']
      split_ifs <;> omega
    exact (card_le_card sub').trans ((card_insert_le _ _).trans (by simp))
  change F.card ≤ 2
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
  omega
end
end StarSupply
namespace StarBud
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {k n d : ℕ} {G : SimpleGraph (Fin k)} {I : Finset ℕ}
  {B : Finset (Fin k)} {c a : ℕ → Fin k}
structure Carve (G : SimpleGraph (Fin k)) (B : Finset (Fin k)) (I : Finset ℕ)
    (c a : ℕ → Fin k) : Prop where
  bud : ∀ i ∈ I, Bud G (c i) (a i)
  stay : ∀ i ∈ I, a i ∈ B
  sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (cut G (c i) (a i)) (cut G (c j) (a j))
  core : ∀ v, v ∈ B ↔ ∀ i ∈ I, v ∉ cut G (c i) (a i)
abbrev Label (n : ℕ) := Fin n ⊕ ℕ × ℕ
variable (G c a)
def slot (i : ℕ) (v : Fin k) :=
  if h : v ∈ leaves G (c i) (a i) then
    ((leaves G (c i) (a i)).equivFin ⟨v,h⟩).val+1 else 0
theorem center (i : ℕ) : slot G c a i (c i) = 0 := by
  exact dif_neg (fun h => (mem.mp h).2.ne rfl)
theorem number (i : ℕ) (v : Fin k) (h : v ∈ leaves G (c i) (a i)) :
    ∃ j < (leaves G (c i) (a i)).card, slot G c a i v = j+1 :=
  ⟨_,Fin.isLt ((leaves G (c i) (a i)).equivFin ⟨v,h⟩),dif_pos h⟩
theorem onto (i j : ℕ) (h : j < (leaves G (c i) (a i)).card) :
    ∃ v ∈ leaves G (c i) (a i), slot G c a i v = j+1 := by
  let e := (leaves G (c i) (a i)).equivFin
  let v := e.symm ⟨j,h⟩
  refine ⟨v,v.property,?_⟩
  rw [slot,dif_pos v.property]
  exact congrArg (fun u => u.val+1) (e.apply_symm_apply ⟨j,h⟩)
theorem slots (i : ℕ) {x y : Fin k} (hx : x ∈ cut G (c i) (a i))
    (hy : y ∈ cut G (c i) (a i)) (e : slot G c a i x = slot G c a i y) : x = y := by
  rcases mem_insert.mp hx with h|h <;> rcases mem_insert.mp hy with l|l
  · exact h.trans l.symm
  · rw [h,center,slot,dif_pos l] at e;omega
  · rw [l,center,slot,dif_pos h] at e;omega
  rw [slot,dif_pos h,slot,dif_pos l] at e
  exact congrArg Subtype.val ((leaves G (c i) (a i)).equivFin.injective
    (Fin.ext (Nat.succ.inj e)))
variable {G c a}
def Matches (f : Fin k → Fin n) (g : Fin k → Label n) (G : SimpleGraph (Fin k))
    (B : Finset (Fin k)) (I : Finset ℕ) (c a : ℕ → Fin k) :=
  (∀ x ∈ B, g x = .inl (f x)) ∧
  ∀ i ∈ I, ∀ x ∈ cut G (c i) (a i), g x = .inr (i,slot G c a i x)
theorem Carve.label (b : Carve G B I c a) (f : Fin k → Fin n) (fi : Set.InjOn f ↑B) :
    ∃ g : Fin k ↪ Label n, Matches f g G B I c a := by
  have all (x) (h : x ∉ B) : ∃ i ∈ I, x ∈ cut G (c i) (a i) := by
    rw [b.core] at h;push Not at h;exact h
  let g : Fin k → Label n := fun x => if h : x ∈ B then .inl (f x) else
    .inr ((all x h).choose,slot G c a (all x h).choose x)
  have m : Matches f g G B I c a := by
    refine ⟨fun x hx => dif_pos hx,?_⟩
    intro i hi x hx
    have out : x ∉ B := fun r => (b.core x).mp r i hi hx
    have z := (all x out).choose_spec
    have e : (all x out).choose = i := by
      by_contra ne;exact disjoint_left.mp (b.sep _ z.1 _ hi ne) z.2 hx
    simp [g,out,e]
  refine ⟨⟨g,?_⟩,m⟩
  intro x y eq
  by_cases l : x ∈ B
  · rw [m.1 x l] at eq
    by_cases r : y ∈ B
    · rw [m.1 y r] at eq;exact fi l r (Sum.inl.inj eq)
    obtain ⟨i,hi,h⟩ := all y r
    rw [m.2 i hi y h] at eq;contradiction
  obtain ⟨i,hi,h⟩ := all x l
  rw [m.2 i hi x h] at eq
  by_cases r : y ∈ B
  · rw [m.1 y r] at eq;contradiction
  obtain ⟨j,hj,w⟩ := all y r
  rw [m.2 j hj y w] at eq
  obtain ⟨rfl,u⟩ := Prod.mk.inj (Sum.inr.inj eq)
  exact slots _ _ _ _ h w u
end
end StarBud
namespace StarBud
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {k n d : ℕ} {G : SimpleGraph (Fin k)} {I : Finset ℕ}
  {B : Finset (Fin k)} {c a : ℕ → Fin k}
variable {f : Fin k → Fin n} {g : Fin k ↪ Label n} {A : ℕ → Fin n} {h : ℕ → ℕ}
def physical (G : SimpleGraph (Fin k)) (B : Finset (Fin k)) (f : Fin k → Fin n) :
    SimpleGraph (Fin n) := SimpleGraph.mk
    (fun x y => x ≠ y ∧ ∃ i ∈ B, ∃ j ∈ B, G.Adj i j ∧ f i = x ∧ f j = y)
    (by
      constructor
      rintro x y ⟨ne,i,hi,j,hj,e,rfl,rfl⟩
      exact ⟨ne.symm,j,hj,i,hi,e.symm,rfl,rfl⟩)
    (by constructor;intro x;exact fun r => r.1 rfl)
def Virtual (A : ℕ → Fin n) (h : ℕ → ℕ) (i : ℕ) (e : Sym2 (Label n)) :=
  (∃ j < h i+1, e = s(.inr (i,0),.inr (i,j+1))) ∨ e = s(.inr (i,0),.inl (A i))
theorem virtualEdge (b : Carve G B I c a) (m : Matches f g G B I c a)
    (atA : ∀ i ∈ I, f (a i) = A i) (cnt : ∀ i ∈ I, (leaves G (c i) (a i)).card = h i+1)
    (i) (hi : i ∈ I) {x y} (hx : x ∈ cut G (c i) (a i)) (e : G.Adj x y) :
    Virtual A h i s(g x,g y) := by
  have z : g (c i) = .inr (i,0) := by rw [m.2 i hi _ (mem_insert_self _ _),center]
  have leaf (v) (hv : v ∈ leaves G (c i) (a i)) :
      Virtual A h i s(g (c i),g v) := by
    obtain ⟨j,l,r⟩ := number G c a i v hv
    rw [cnt i hi] at l
    exact Or.inl ⟨j,l,by rw [z,m.2 i hi _ (mem_insert_of_mem hv),r]⟩
  by_cases hy : y ∈ cut G (c i) (a i)
  · rcases ((b.bud i hi).internal hx hy).mp e with ⟨rfl,u⟩|⟨rfl,u⟩
    · exact leaf _ u
    rw [Sym2.eq_swap]
    exact leaf _ u
  obtain ⟨l,r⟩ := ((b.bud i hi).boundary hx hy).mp e
  exact Or.inr (by rw [l,r,z,m.1 _ (b.stay i hi),atA i hi])
theorem exactEdges (b : Carve G B I c a) (m : Matches f g G B I c a)
    (atA : ∀ i ∈ I, f (a i) = A i) (cnt : ∀ i ∈ I, (leaves G (c i) (a i)).card = h i+1)
    (e : Sym2 (Label n)) :
    e ∈ (G.map g).edgeSet ↔
    (∃ z ∈ (physical G B f).edgeSet, e = Sym2.map Sum.inl z) ∨ ∃ i ∈ I, Virtual A h i e := by
  have put {x y} (l : G.Adj x y) : s(g x,g y) ∈ (G.map g).edgeSet :=
    SimpleGraph.map_adj_apply.mpr l
  constructor
  · induction e using Sym2.inductionOn with
    | _ x y =>
      intro p
      obtain ⟨v,w,t,rfl,rfl⟩ := (SimpleGraph.map_adj g G x y).mp p
      by_cases u : v ∈ B
      · by_cases r : w ∈ B
        · have ne : f v ≠ f w := fun h => t.ne (g.injective (by rw [m.1 _ u,m.1 _ r,h]))
          refine Or.inl ⟨s(f v,f w),?_,by rw [m.1 _ u,m.1 _ r,Sym2.map_mk]⟩
          exact ⟨ne,v,u,w,r,t,rfl,rfl⟩
        rw [b.core] at r;push Not at r
        obtain ⟨i,hi,r⟩ := r
        exact Or.inr ⟨i,hi,by rw [Sym2.eq_swap];exact virtualEdge b m atA cnt i hi r t.symm⟩
      rw [b.core] at u;push Not at u
      obtain ⟨i,hi,u⟩ := u
      exact Or.inr ⟨i,hi,virtualEdge b m atA cnt i hi u t⟩
  rintro (⟨z,hz,rfl⟩|⟨i,hi,p⟩)
  · induction z using Sym2.inductionOn with
    | _ x y =>
      change (physical G B f).Adj x y at hz
      obtain ⟨_,v,hv,w,hw,l,rfl,rfl⟩ := hz
      rw [Sym2.map_mk,← m.1 _ hv,← m.1 _ hw]
      exact put l
  have z : g (c i) = .inr (i,0) := by rw [m.2 i hi _ (mem_insert_self _ _),center]
  rcases p with ⟨j,l,rfl⟩|rfl
  · rw [← cnt i hi] at l
    obtain ⟨v,hv,eq⟩ := onto G c a i j l
    have r := put (mem.mp hv).2
    rwa [z,m.2 i hi _ (mem_insert_of_mem hv),eq] at r
  have r := put (b.bud i hi).base
  rwa [z,m.1 _ (b.stay i hi),atA i hi] at r
end
end StarBud
namespace StarBud
open Finset SimpleGraph StarFive
open scoped Classical
noncomputable section
variable {k n d : ℕ} {G : SimpleGraph (Fin k)} {I : Finset ℕ}
  {B : Finset (Fin k)} {c a : ℕ → Fin k}
end
end StarBud
namespace StarBud
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {k n d : ℕ} {G : SimpleGraph (Fin k)} {I : Finset ℕ}
  {B : Finset (Fin k)} {c a : ℕ → Fin k}
def free (I : Finset ℕ) (Z : ℕ → Finset (Fin n)) := univ \ I.biUnion Z
theorem available {Z : ℕ → Finset (Fin n)} {A : ℕ → Fin n}
    (inA : ∀ i ∈ I, A i ∉ Z i)
    (sep : ∀ i j, i ∈ I → j ∈ I → i < j →
      Disjoint (insert (A i) (Z i)) (insert (A j) (Z j))) :
    (∀ i ∈ I, A i ∈ free I Z) ∧ Set.InjOn A ↑I := by
  have e (i j) (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j) :
      A i ∉ insert (A j) (Z j) := by
    have s := (lt_or_gt_of_ne ne).elim (sep i j hi hj) (fun h => (sep j i hj hi h).symm)
    exact disjoint_left.mp s (mem_insert_self _ _)
  refine ⟨?_,fun i hi j hj h => by_contra fun z => e i j hi hj z (mem_insert.mpr (.inl h))⟩
  intro i hi
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro h
  obtain ⟨j,hj,r⟩ := mem_biUnion.mp h
  by_cases q : i = j
  · exact inA j hj (q ▸ r)
  exact e i j hi hj q (mem_insert_of_mem r)
end
end StarBud
namespace StarBud
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {k n d : ℕ} {G : SimpleGraph (Fin k)} {I : Finset ℕ}
  {B : Finset (Fin k)} {c a : ℕ → Fin k}
end
end StarBud
namespace StarRunE
open StarFlow StarWalk StarStop StarState StarClock Finset StarFair StarLocal
open scoped Classical
noncomputable section
variable {S H I : Type} {W : S → Finset H} {s : S}
theorem viaBill (m : Move W s) (two : 2 ≤ m.L) :
    risk m ≤ 4*m.bal.bill m.o m.B := by
  let P := StarEdge.pairs m.L
  let r := m.bal.r
  let l := (m.L : ℝ)
  have sizep := m.w.pos
  have head : 1 / size (W s) ≤ r := by
    have h : m.w.β * size (W s) ≤ size (W s) :=
      (m.w.deg m.v).trans (by exact_mod_cast card_le_univ _)
    exact (one_div_le_one_div_of_le (mul_pos m.w.db sizep) h).trans (le_max_left _ _)
  have hp : 0 ≤ P := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have rp : 0 < r := m.bal.rp
  have hi : 0 < 1-P*r := sub_pos.mpr m.small
  have lp : 2 ≤ l := by unfold l;exact_mod_cast two
  have pl : l ≤ 2*P := by unfold P;rw [StarEdge.pairs_eq];unfold l at *;nlinarith
  have cost : l*(r*(P*r)/(1-P*r)) ≤ m.bal.bill m.o m.B := by
    refine le_add_of_nonneg_right (sum_nonneg ?_)
    intro i h
    exact (abs_nonneg _).trans (m.bal.decay m.o m.v m.ρ m.B m.start i (mem_range.mp h) m.v)
  have main : l^2*r^2/(1-P*r) ≤ 2*m.bal.bill m.o m.B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left cost (by norm_num : (0:ℝ) ≤ 2))
    rw [← mul_div_assoc,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hi.le
    nlinarith only [mul_le_mul_of_nonneg_right pl (show 0 ≤ l*r^2 by positivity)]
  have extra : (l*(1/size (W s)))^2 ≤ 2*m.bal.bill m.o m.B := by
    refine le_trans ?_ main
    rw [le_div_iff₀ hi,mul_pow]
    have z := pow_le_pow_left₀ (one_div_pos.mpr sizep).le head 2
    exact (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))).trans
      (mul_le_mul_of_nonneg_left z (sq_nonneg _))
  unfold risk
  linarith only [max_le main extra]
theorem charge [Fintype S] (m : Move W s) (two : 2 ≤ m.L) (c : ℝ) (cn : m.noise ≤ c) :
    overhead m ≤ 4*(1+c)*m.toll := by
  let M := size (W s)
  let l := (m.L : ℝ)
  have pos : 0 < M-l := sub_pos.mpr m.spare
  have id : M/(M-l) = 1+m.noise := by
    change M/(M-l) = 1+l/(M-l)
    field_simp;ring
  have q : 0 ≤ m.toll := (abs_nonneg _).trans (m.drift ∅ 0).1
  calc
    _ ≤ 4*m.bal.bill m.o m.B * (M/(M-l))^2 :=
      mul_le_mul_of_nonneg_right (viaBill m two) (sq_nonneg _)
    _ = 4*(1+m.noise)*m.toll := by
      rw [← id]
      change _ = 4*(M/(M-l))*(M*m.bal.bill m.o m.B/(M-l))
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) q
variable [Fintype H] {k : ℕ} {p : Book H k} {T : I → Finset H} (b : Budget p T)
omit [Fintype H] in
theorem rise (gu : b.γ ≤ 1) (j : ℕ) (hj : j < p.len) : 0 ≤ b.R (j+1)-b.R j := by
  have sp : 0 < p.left j - p.L j := by
    have z := (p.monotone (j+1) p.len hj le_rfl).trans_lt p.room
    rw [p.add j hj] at z
    unfold Book.left;rw [sub_sub];exact sub_pos.mpr (by exact_mod_cast z)
  have mp : 0 < p.left j := by linarith [Nat.cast_nonneg (α := ℝ) (p.L j)]
  have ap : 0 < scale b.β := by have := b.bp;unfold scale;positivity
  have z : 0 ≤ (if p.parent j = none then 0 else scale b.β) := by split <;> positivity
  have cp : 0 ≤ StarEdge.pairs (p.L j) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have rho : 0 ≤ 1-b.γ/4 := by linarith
  apply le_trans _ (b.grow j hj)
  unfold drift StarFair.charge
  dsimp only
  exact div_nonneg (mul_nonneg mp.le (add_nonneg (by positivity)
    (sum_nonneg fun i _ => by positivity))) sp.le
end
end StarRunE
namespace StarRunE
open StarFlow StarWalk StarState StarClock Finset StarFair StarLocal StarRates
open scoped Classical
noncomputable section
variable {H I : Type} [Fintype H] {k : ℕ} {p : Book H k} {T : I → Finset H} (b : Budget p T)
end
end StarRunE
namespace StarDebit
open Finset StarLocal StarFair StarKernel StarTree StarFive StarState StarClock StarHost StarConvert
open scoped Classical
noncomputable section
variable {H I : Type} {k d L : ℕ}
def Branch (o : Window.Order L) (d : ℕ) :=
  ∀ v, ((indices L).filter fun i => o.par i = v).card ≤ d
theorem branch {p : ℕ → ℕ} {D V S : Finset ℕ} {r : ℕ}
    (b : Piece p D V r) (sub : V ⊆ S) (deg : ∀ i, (StarCut.children p S i).card ≤ d) :
    Branch b.order d := by
  intro i
  let C := (indices V.card).filter fun j => b.order.par j = i
  have incl : C.image (idx V) ⊆ StarCut.children p S (idx V i) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨u,v⟩ := mem_filter.mp hj
    have a := mem_range.mp (mem_erase.mp u).2
    have z := Nat.pos_of_ne_zero (mem_erase.mp u).1
    have w := b.order.prior j z a
    rw [v] at w
    refine mem_filter.mpr ⟨sub (idx_mem j a),?_,(sorted (w.trans a) a).mpr w⟩
    change localPar p V j = i at v
    rw [← (b.parent j z a).2,v]
  have z := (card_le_card incl).trans (deg _)
  rw [card_image_of_injOn ((idx_inj V).mono (show (↑C : Set ℕ) ⊆ ↑(range V.card) from
    fun _ hj => (mem_erase.mp (mem_filter.mp hj).1).2))] at z
  exact z
theorem fibers (o : Window.Order L) (bd : Branch o d) (f : ℕ → ℝ)
    (fp : ∀ i < L, 0 ≤ f i) :
    ∑ i ∈ indices L, f (o.par i) ≤ d * ∑ i ∈ range L, f i := by
  calc
    _ = ∑ i ∈ indices L, ∑ v ∈ range L, if o.par i = v then f v else 0 := by
      apply sum_congr rfl
      intro i hi
      have l := mem_range.mp (mem_erase.mp hi).2
      have t := (o.prior i (Nat.pos_of_ne_zero (mem_erase.mp hi).1) l).trans l
      simp [t]
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun v hv => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast bd v) (fp v (mem_range.mp hv))
theorem realBranch {p : ℕ → ℕ} {l K q : ℕ} {f : ℕ → Fin k}
    {G : SimpleGraph (Fin k)} {B : Finset (Fin k)}
    (u : Listing G B l f p) (deg : G.maxDegree ≤ d) (a : Calendar p d K (range l) (q+1))
    (J : H → Finset H) (W : Finset H) (v : H) (fit : l ≤ k) (room : l < W.card)
    (j : ℕ) : Branch ((realBook a u.inj J W v fit room).ord j) d :=
  branch (piece a j) (StarConvert.sub a j) (u.degree deg)
theorem later {p : ℕ → ℕ} {l K q : ℕ} (a : Calendar p d K (range l) (q+1))
    (j : ℕ) (hj : j < q+1) (jp : 0 < j) : K ≤ (block a j).card := by
  rw [block,min_eq_left (by omega)]
  exact a.low j hj jp
end
end StarDebit
namespace StarDebit
open Finset StarLocal StarFair StarKernel StarTree StarFive StarState StarClock StarHost StarConvert
open scoped Classical
noncomputable section
variable {H I : Type} {k d L : ℕ}
open StarWalk
def errRate (θ β γ D : ℝ) := 8*θ/(β*γ)+θ/(D*β)
variable {V : Type} [Fintype V] (w : Window V) (a : Plan w)
theorem irregular (γ : ℝ) (gp : 0 < γ) (code : γ*size V ≤ w.k) (tp : 0 ≤ w.θ)
    (dp : 0 < w.D) :
    (toll w/size V+w.θ/w.D/vol w.N)*size V^2 ≤ errRate w.θ w.β γ w.D := by
  have m := w.pos
  have bp := w.db
  have kp := (mul_pos gp m).trans_le code
  rw [add_mul]
  refine add_le_add ?_ ?_
  · have z := div_le_div_of_nonneg_left (show 0 ≤ 4*(2*w.θ/w.β) by positivity)
      (mul_pos gp m) code
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right z m.le) (sq_nonneg _)).trans ?_
    exact le_of_eq (by field_simp;ring)
  · have z := div_le_div_of_nonneg_left (show 0 ≤ w.θ/w.D by positivity)
      (show 0 < w.β*size V^2 by positivity) w.volume.1
    refine (mul_le_mul_of_nonneg_right z (sq_nonneg _)).trans ?_
    exact le_of_eq (by field_simp)
theorem debit (o : Window.Order L) (B : ℝ) (l : 0 < L) (hd : 1 ≤ d)
    (bd : Branch o d) (small : StarEdge.pairs L*a.r < 1)
    (ap : ∀ i < L, 0 ≤ a.atom o B i) :
    a.fee o B ≤ 2*(d*a.r*a.bill o B + ((L-1:ℕ):ℝ)*(toll w/size V+w.θ/w.D/vol w.N)) := by
  let P := StarEdge.pairs L
  let r := a.r
  have rp : 0 < r := a.rp
  have pp : 0 ≤ P := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have t : 0 < 1-P*r := sub_pos.mpr small
  have co : (indices L).card = L-1 := by
    rw [indices,card_erase_of_mem (mem_range.mpr l),card_range]
  have h : (((L-1:ℕ):ℝ)) ≤ d*(L:ℝ) := by
    exact_mod_cast (show L-1 ≤ d*L by exact (Nat.sub_le _ _).trans (Nat.le_mul_of_pos_left _ hd))
  have u := mul_le_mul_of_nonneg_right h (show 0 ≤ r^2*(P*r)/(1-P*r) by positivity)
  have v := mul_le_mul_of_nonneg_right (fibers o bd (a.atom o B) ap) rp.le
  simp only [Plan.fee,Plan.cost,sum_add_distrib,sum_const,nsmul_eq_mul,co,← sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  unfold Plan.bill
  unfold r P at *
  simp only [div_eq_mul_inv] at u ⊢
  linarith only [u,v]
theorem absorbed (o : Window.Order L) (B γ A : ℝ) (l : 0 < L) (hd : 1 ≤ d)
    (bd : Branch o d) (small : StarEdge.pairs L*a.r < 1)
    (ap : ∀ i < L, 0 ≤ a.atom o B i) (gp : 0 < γ) (code : γ*size V ≤ w.k)
    (tp : 0 ≤ w.θ) (dp : 0 < w.D) (cap : a.r ≤ A/size V) :
    a.fee o B * size V^2 ≤ 2*d*A*(size V*a.bill o B) +
      2*((L-1:ℕ):ℝ)*errRate w.θ w.β γ w.D := by
  have m := w.pos
  have pp : 0 ≤ StarEdge.pairs L := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have rp := a.rp
  have t := sub_pos.mpr small
  have bp : 0 ≤ a.bill o B := add_nonneg (by positivity)
    (sum_nonneg fun i hi => ap i (mem_range.mp hi))
  have h := mul_le_mul_of_nonneg_right ((le_div_iff₀ m).mp cap)
    (show 0 ≤ 2*d*size V*a.bill o B by positivity)
  have u := mul_le_mul_of_nonneg_left (irregular w γ gp code tp dp)
    (show 0 ≤ 2*((L-1:ℕ):ℝ) by positivity)
  have v := mul_le_mul_of_nonneg_right (debit w a o B l hd bd small ap) (sq_nonneg (size V))
  linarith only [h,u,v]
end
end StarDebit
namespace StarFair.Budget
open StarHost StarLocal StarWalk StarStop Finset StarState StarClock StarKernel
open scoped Classical
noncomputable section
variable {H I : Type} {k : ℕ} {p : Book H k} {T : I → Finset H} (b : Budget p T)
theorem cert {j : ℕ} {s : State k H} (h : b.Good j s) :
    ∃ a : Cell p j s, (turn h.1 h.2.1 a).noise ≤ b.c ∧
    (turn h.1 h.2.1 a).toll ≤ b.R (j+1) - b.R j ∧
    a.w.D = b.D ∧ a.w.θ = b.u + b.B ∧ a.w.β = b.β ∧ b.γ*size (pool s) ≤ a.w.k ∧
    a.bal.r ≤ scale b.β/size (pool s) ∧ b.γ/4 ≤ a.bal.δ ∧ a.bal.δ ≤ 1 := by
  obtain ⟨hj,v,g⟩ := h
  have m := p.amount v
  have sp := p.spare hj v
  have pos := lt_of_le_of_lt (Nat.cast_nonneg (α := ℝ) _) sp
  have pp : 0 < ((pool s).card:ℝ) := by simpa [size] using pos
  have ok (i) : |frac (pool s) (test p.J i) - b.ref (.inl i)| ≤ b.B := by
    have z := lt_of_not_ge (show ¬b.radius s ≤ |b.Y (.inl i) s| from fun e => g ⟨_,e⟩)
    exact z.le.trans (by unfold radius;rw [v.1];exact b.bound j hj.le)
  obtain ⟨⟨w,nw,dw,tw,bw,kw⟩,roots⟩ :=
    tests (pool s) p.J b.sym (fun i => b.ref (.inl i)) b.D b.β b.u b.B (b.K j)
      pp b.bp b.low b.degree (fun x y => by
        have f := (b.code j hj).2 x y
        rw [m] at f
        simpa [size] using f) ok
  obtain ⟨a,cap,lower,upper⟩ := calibrate w b.γ b.gp
    (by rw [kw,← m]; exact (b.code j hj).1) (by rw [tw,bw];exact b.flat)
  rw [bw] at cap
  have sm := b.small j hj
  rw [m] at sm
  have l : 0 ≤ StarEdge.pairs (p.L j) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have x := (mul_le_mul_of_nonneg_left cap l).trans sm
  obtain ⟨i,hi⟩ := card_pos.mp (by exact_mod_cast pp : 0 < (pool s).card)
  have theta := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (w.spread ⟨i,hi⟩)) w.pos
  have dp : 0 < w.D := by linarith [w.low,w.db]
  let z : Cell p j s := ⟨w,nw,⟨i,hi⟩,by rw [bw];exact roots,dp,a,x.trans_lt (by norm_num)⟩
  refine ⟨z,?_,?_,dw,tw,bw,by change _ ≤ (w.k:ℝ);rw [kw,← m];exact (b.code j hj).1,cap,lower,upper⟩
  · have f := b.noise j hj
    rw [m] at f
    exact f
  have f := b.grow j hj
  unfold drift at f
  rw [m] at f
  refine le_trans ?_ f
  let t := turn hj v z
  have e : t.B ≤ (if p.parent j = none then 0 else scale b.β) := by
    change (if p.parent j = none then 0 else a.r * size (pool s)) ≤ _
    split
    · exact le_rfl
    exact (le_div_iff₀ pos).mp cap
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (chargeBound w a (p.ord j) _ _ _ t.B cap lower upper sm t.bpos e) pos.le)
    (sub_nonneg.mpr sp.le)
def pickF (j : ℕ) (s : State k H) : Option (Move pool s) :=
  if h : b.Good j s then some (turn h.1 h.2.1 (b.cert h).choose) else none
theorem liveF {j : ℕ} {s : State k H} {m : Move pool s} (h : b.pickF j s = some m) :
    m.noise ≤ b.c ∧ ∀ x, 0 < m.q.p x →
      m.toll ≤ b.radius (m.next x) - b.radius s ∧ p.Valid (j+1) (m.next x) := by
  unfold pickF at h
  split at h
  · rename_i good
    cases h
    have f := (b.cert good).choose_spec
    refine ⟨f.1,fun x hx => ⟨?_,preserve good.1 good.2.1 _ x hx⟩⟩
    change _ ≤ b.R (s.1.val+1) - b.R s.1.val
    rw [good.2.1.1]
    exact f.2.1
  contradiction
variable [Fintype H] [Fintype I]
def TraceF := safeTrace (process pool b.pickF) put b.Y b.radius p.start
omit [Fintype I] in
theorem validF (j : ℕ) (limit : j ≤ p.len) (s : State k H) (h : b.TraceF j s) :
    p.Valid j s ∧ ¬bad b.Y b.radius s := by
  induction j generalizing s with
  | zero =>
    obtain ⟨rfl,g⟩ := h
    exact ⟨p.initial,g⟩
  | succ j ih =>
    obtain ⟨gs,u,t,z,ht,rfl⟩ := h
    obtain ⟨v,g⟩ := ih (by omega) u z
    by_cases hj : j < p.len
    · have h0 : b.Good j u := ⟨hj,v,g⟩
      have e : b.pickF j u = some (turn hj v (b.cert h0).choose) := dif_pos h0
      simp only [process,e,Move.step] at ht
      obtain ⟨x,hx,rfl⟩ := StarRun.preimage _ _ _ ht
      exact ⟨((b.liveF e).2 x hx).2,gs⟩
    · omega
end
end StarFair.Budget
namespace StarRunF
open StarFlow StarWalk StarStop StarState StarClock Finset StarFair StarLocal
open scoped Classical
noncomputable section
variable {H I : Type} [Fintype H] {k : ℕ} {p : Book H k} {T : I → Finset H} (b : Budget p T)
def go (j : ℕ) (s : State k H) : Option (Turn pool s) :=
  if h : b.Good j s then
    some ⟨turn h.1 h.2.1 (b.cert h).choose,p.active _ h.1,(b.cert h).choose.dp⟩ else none
def cap (j : ℕ) (F : ∀ s : State k H, Turn pool s → ℝ) : ℝ :=
  max 0 (univ.sup' (show (univ : Finset (State k H)).Nonempty from ⟨p.start,mem_univ _⟩)
    fun s => ((go b j s).map (F s)).getD 0)
theorem atCap (j : ℕ) (s : State k H) (t : Turn pool s) (e : go b j s = some t)
    (F : ∀ s : State k H, Turn pool s → ℝ) : F s t ≤ cap b j F := by
  have q := le_sup' (fun u => ((go b j u).map (F u)).getD 0) (mem_univ s)
  simp only [e,Option.map_some,Option.getD_some] at q
  exact q.trans (le_max_right _ _)
theorem capBound (j : ℕ) (F : ∀ s : State k H, Turn pool s → ℝ) (z : ℝ)
    (zp : 0 ≤ z) (h : ∀ s t, go b j s = some t → F s t ≤ z) :
    cap b j F ≤ z := by
  refine max_le zp (sup'_le _ _ (fun s _ => ?_))
  cases e : go b j s with
  | none => exact zp
  | some t => exact h s t e
theorem clock {j : ℕ} {s : State k H} {t : Turn pool s} (e : go b j s = some t) :
    s.1.val = j ∧ j < p.len ∧ ∀ u, 0 < t.m.step.p u → u.1.val = j+1 := by
  unfold go at e
  split at e
  · rename_i h
    cases e
    refine ⟨h.2.1.1,h.1,fun u hu => ?_⟩
    obtain ⟨x,_,rfl⟩ := StarRun.preimage _ _ _ hu
    exact congrArg Nat.succ h.2.1.1
  contradiction
def sched : Schedule (State k H) H where
  W := pool
  start := p.start
  turn := go b
  clock := fun s => min s.1.val p.len
  len := p.len
  r := fun j => cap b j (fun _ t => overhead t.m)
  c := fun j => cap b j (fun _ t => t.toll)
  rp := fun _ => le_max_left _ _
  cp := fun _ => le_max_left _ _
  zero := by simp [p.zero]
  endAt := fun _ => min_le_right _ _
  progress := by
    intro j s t e u hu
    obtain ⟨a,d,f⟩ := clock b e
    rw [f _ hu,a];omega
  riskCap := by
    intro j s t e
    obtain ⟨a,d,_⟩ := clock b e
    rw [a,min_eq_left d.le]
    exact atCap b j s t e (fun _ t => overhead t.m)
  costCap := by
    intro j s t e
    obtain ⟨a,d,_⟩ := clock b e
    rw [a,min_eq_left d.le]
    exact atCap b j s t e (fun _ t => t.toll)
def law (j : ℕ) := (sched b).plan.paths j
theorem project (n : ℕ) (f : State k H → ℝ) :
    mean (law b n) (fun x => f x.1) =
    mean (stopped (process pool b.pickF) put b.Y b.radius p.start n) f := by
  induction n generalizing f with
  | zero => simp [law,Plan.paths,stopped,run,mean_pure,sched,Schedule.plan]
  | succ n ih =>
    unfold law Plan.paths stopped
    rw [evolve,evolve]
    refine Eq.trans ?_ (ih _)
    refine sum_congr rfl ?_
    rintro ⟨s,G⟩ _
    apply congrArg (_ * ·)
    change mean ((sched b).plan.K n (s,G)) (fun z => f z.1) =
      mean (process pool b.pickF n s) (fun v => f (stop b.Y b.radius put n s v))
    by_cases hg : b.Good n s
    · have e := hg.2.2
      simp only [Plan.K,Schedule.plan,sched,go,process,Budget.pickF,dif_pos hg,
        Turn.draw,Move.step,StarRun.pushmean,stop,if_neg e,put]
      exact StarRun.pushmean _ _ _
    · simp only [Plan.K,Schedule.plan,sched,go,process,Budget.pickF,dif_neg hg,mean_pure]
      unfold stop
      split <;> rfl
def fail (x : Hist (State k H) H) := bad b.Y b.radius x.1
variable [Fintype I]
def loss := (Fintype.card (Tests H I):ℝ)*(2*Real.exp (-(b.gap^2)/(2*p.len*b.c^2)))
open StarEdge
theorem failure (hp : 0 < p.len) : mass (law b p.len).p (fail b) ≤ loss b := by
  have ctl := StarFair.control pool (sets p T) b.ref b.radius b.pickF b.c p.len b.cp.le
    (fun _ _ _ _ _ h => ⟨(b.liveF h).1,fun x hx => ((b.liveF h).2 x hx).1⟩)
  have hs : ∀ i, |b.Y i p.start| + b.gap ≤ b.radius p.start := by
    intro i;unfold Budget.radius; rw [p.zero];exact b.start i
  have safe : ¬bad b.Y b.radius p.start := fun ⟨i,hi⟩ => by linarith [hs i,b.margin]
  rw [mass_mean]
  unfold fail
  rw [project b _ (fun s => if bad b.Y b.radius s then 1 else 0),← mass_mean,
    first_exit,if_neg safe,zero_add]
  exact stopped_bound _ _ _ _ _ _ _ _ b.cp b.margin hp ctl hs
theorem survive (hp : 0 < p.len) :
    1-loss b ≤ mass (law b p.len).p (fun x => ¬ fail b x) := by
  have t := split_mass (law b p.len).p (fail b) (fun _ => True)
  simp only [true_and,show mass (law b p.len).p (fun _ => True) = 1 by
    simp [mass,(law b p.len).total]] at t
  linarith [failure b hp]
variable (hp : 0 < p.len) (small : loss b < 1)
def realLaw := reject (law b p.len) (fail b) ((sub_pos.mpr small).trans_le (survive b hp))
theorem edge (x y : H) (ne : x ≠ y) :
    mass (realLaw b hp small).p (fun z => y ∈ z.2 x) ≤
    (if x ∈ pool p.start ∧ y ∈ pool p.start then (sched b).plan.price else 0)/(1-loss b) := by
  unfold realLaw
  rw [accepted_law,conditional (law b p.len).total]
  have hi := (sched b).plan.edge x y ne p.len
  refine div_le_div₀ ((StarEdge.nonneg (law b p.len).pos _).trans hi) ?_ (sub_pos.mpr small) (survive b hp)
  exact le_trans (StarEdge.mono (law b p.len).pos (fun _ h => h.1)) hi
theorem support (x : Hist (State k H) H) (hx : 0 < (realLaw b hp small).p x) :
    b.TraceF p.len x.1 ∧ p.Valid p.len x.1 := by
  have g : ¬fail b x := by
    by_contra h
    simp [realLaw,reject,h] at hx
  have pos : 0 < (law b p.len).p x := by
    simp only [realLaw,reject,if_pos g] at hx
    simpa using (lt_div_iff₀ ((sub_pos.mpr small).trans_le (survive b hp))).mp hx
  suffices ht : b.TraceF p.len x.1 from ⟨ht,(b.validF _ le_rfl _ ht).1⟩
  apply recover _ _ _ _ _ _ _ g
  have h := project b p.len (fun s => if s = x.1 then 1 else 0)
  simp only [mean,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true] at h
  rw [← h]
  exact sum_pos' (fun i _ => by split <;> simp [Law.pos]) ⟨x,mem_univ _,by simpa using pos⟩
end
end StarRunF
namespace StarRunF
open StarFlow StarWalk StarStop StarState StarClock Finset StarFair StarLocal StarDebit StarRates
open scoped Classical
noncomputable section
variable {H I : Type} [Fintype H] {k d : ℕ} {p : Book H k} {T : I → Finset H} (b : Budget p T)
def penalty := errRate (b.u+b.B) b.β b.γ b.D
def count (p : Book H k) (j : ℕ) : ℝ := ↑(p.L j-1 : ℕ)
def feeCap (d j : ℕ) :=
  2*d*scale b.β*(p.left j-p.L j)*(b.R (j+1)-b.R j)+2*count p j*penalty b
omit [Fintype H] in
theorem positive : 0 < b.D ∧ 0 ≤ b.u+b.B ∧ 0 ≤ penalty b := by
  obtain ⟨x,_⟩ := card_pos.mp (Nat.zero_lt_of_lt p.room)
  have u := (abs_nonneg _).trans (b.degree x)
  have y := b.start (.inl (.inl x))
  have m := b.margin
  have h := b.bound 0 (Nat.zero_le _)
  have z := b.bp
  have t : 0 ≤ b.u+b.B := by linarith [abs_nonneg (StarHost.frac (pool p.start) (sets p T (.inl (.inl x))) - b.ref (.inl (.inl x)))]
  have l : 0 < b.D := by linarith [b.low]
  have gp := b.gp
  exact ⟨l,t,by unfold penalty errRate;positivity⟩
omit [Fintype H] in
theorem leftpos {j : ℕ} (hj : j < p.len) : 0 < p.left j - p.L j := by
  have z := (p.monotone (j+1) p.len hj le_rfl).trans_lt p.room
  rw [p.add j hj] at z
  unfold Book.left;rw [sub_sub];exact sub_pos.mpr (by exact_mod_cast z)
theorem payStep (gu : b.γ ≤ 1) (hd : 1 ≤ d) (j) (hj : j < p.len)
    (bd : Branch (p.ord j) d) :
    (sched b).c j ≤ 2*count p j/b.D + feeCap b d j := by
  obtain ⟨dp,tp,ep⟩ := positive b
  have cp : 0 ≤ count p j := Nat.cast_nonneg _
  have bp := b.bp
  have sp := leftpos hj
  have up := StarRunE.rise b gu j hj
  have fp : 0 ≤ feeCap b d j := by unfold feeCap scale;positivity
  refine capBound b j _ _ (by positivity) ?_
  intro s t e
  unfold go at e
  split at e
  · rename_i h
    cases e
    let a := (b.cert h).choose
    let m := turn h.1 h.2.1 a
    let t : Turn pool s := ⟨m,p.active j hj,a.dp⟩
    obtain ⟨_,toll,ed,et,eb,code,cap,_,_⟩ := (b.cert h).choose_spec
    refine localCost t b.D (feeCap b d j) dp ed.ge ?_ fp
    have z : m.bal.fee m.o m.B * size (pool s)^2 ≤
        2*d*scale b.β*(size (pool s)*m.bal.bill m.o m.B) + 2*count p j*penalty b := by
      have f := absorbed m.w m.bal m.o m.B b.γ (scale b.β) t.hl hd bd m.small
        (fun i hi => (abs_nonneg _).trans (m.bal.decay m.o m.v m.ρ m.B m.start i hi m.v))
        b.gp code (by change 0 ≤ a.w.θ;rw [show a.w.θ = _ from et];exact tp) t.hd cap
      have q : errRate m.w.θ m.w.β b.γ m.w.D = penalty b := by
        change errRate a.w.θ a.w.β b.γ a.w.D = _
        rw [show a.w.θ = _ from et,show a.w.β = _ from eb,show a.w.D = _ from ed];rfl
      rw [q] at f
      exact f
    unfold feeCap
    refine z.trans (add_le_add ?_ le_rfl)
    have id := p.amount h.2.1
    change size (pool s)*m.bal.bill m.o m.B / (size (pool s)-p.L j) ≤ _ at toll
    rw [← id] at toll ⊢
    rw [mul_assoc (2*d*scale b.β),mul_comm (p.left j - p.L j)]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ sp).mp toll) (by unfold scale;positivity)
  contradiction
end
end StarRunF
namespace StarRunF
open StarFlow StarWalk StarStop StarState StarClock Finset StarFair StarLocal StarDebit StarRates
open scoped Classical
noncomputable section
variable {H I : Type} [Fintype H] {k d : ℕ} {p : Book H k} {T : I → Finset H} (b : Budget p T)
omit [Fintype H] in
theorem single {S : Type} {W : S → Finset H} {s : S} (m : Move W s) (A : ℝ)
    (l : m.L = 1) (z : m.B = 0) (cap : m.bal.r ≤ A/size (W s)) :
    overhead m ≤ (A/(size (W s)-1))^2 := by
  have h := m.spare
  rw [l,Nat.cast_one] at h
  have p := m.w.pos
  have q : StarEdge.pairs m.L = 0 := by rw [l];simp [StarEdge.pairs]
  have bz : m.bal.bill m.o m.B = 0 := by
    simp [StarKernel.Plan.bill,z,q,StarKernel.Plan.atom,StarKernel.Plan.rel]
  have head : 1 / size (W s) ≤ m.bal.r := by
    have g : m.w.β * size (W s) ≤ size (W s) :=
      (m.w.deg m.v).trans (by exact_mod_cast card_le_univ _)
    exact (one_div_le_one_div_of_le (mul_pos m.w.db p) g).trans (le_max_left _ _)
  unfold overhead risk
  rw [bz,q,l,Nat.cast_one]
  simp only [mul_zero,zero_add,one_pow,one_mul,zero_mul,sub_zero,div_one,
    max_eq_left (pow_le_pow_left₀ (one_div_pos.mpr p).le head 2)]
  rw [← mul_pow]
  apply pow_le_pow_left₀ (mul_nonneg m.bal.rp.le (div_nonneg p.le (sub_nonneg.mpr h.le)))
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ p).mp cap) (sub_nonneg.mpr h.le)
def initRisk := (scale b.β/(p.left 0-1))^2
theorem totalRisk (gu : b.γ ≤ 1) (first : p.parent 0 = none)
    (two : ∀ j < p.len, 0 < j → 2 ≤ p.L j) :
    ∑ j ∈ range p.len, (sched b).r j ≤
      initRisk b + 4*(1+b.c)*(b.R p.len-b.R 0) := by
  have cp := b.cp
  have ip : 0 ≤ initRisk b := sq_nonneg _
  have aux (n : ℕ) (hn : n ≤ p.len) :
      ∑ j ∈ range n, (sched b).r j ≤ initRisk b + 4*(1+b.c)*(b.R n-b.R 0) := by
    induction n with
    | zero => simpa using ip
    | succ j ih =>
      rw [sum_range_succ]
      have dp := StarRunE.rise b gu j hn
      by_cases big : 2 ≤ p.L j
      · have r : (sched b).r j ≤ 4*(1+b.c)*(b.R (j+1)-b.R j) := by
          refine capBound b j _ _ (by positivity) ?_
          intro s t e
          unfold go at e
          split at e
          · rename_i h
            cases e
            have u := (b.cert h).choose_spec
            exact (StarRunE.charge (turn h.1 h.2.1 (b.cert h).choose) big b.c u.1).trans
              (mul_le_mul_of_nonneg_left u.2.1 (by positivity))
          contradiction
        linarith [ih (by omega)]
      have z : j = 0 := by by_contra e; exact big (two j hn (by omega))
      subst j
      have sz : p.L 0 = 1 := by have := p.active 0 hn;omega
      rw [range_zero,sum_empty,zero_add]
      refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (by positivity) dp))
      refine capBound b 0 _ _ ip ?_
      intro s t e
      unfold go at e
      split at e
      · rename_i h
        cases e
        unfold initRisk
        rw [p.amount h.2.1]
        apply single _ _ sz _ (b.cert h).choose_spec.2.2.2.2.2.2.1
        simp [StarFair.turn,StarFair.make,first]
      contradiction
  exact aux _ le_rfl
end
end StarRunF
namespace StarRunF
open StarFlow StarWalk StarStop StarState StarClock Finset StarFair StarLocal StarDebit StarRates
open scoped Classical
noncomputable section
variable {H I : Type} [Fintype H] {k d : ℕ} {p : Book H k} {T : I → Finset H} (b : Budget p T)
def extra (d : ℕ) := 2*d*scale b.β*p.left 0*(b.R p.len-b.R 0) +
  2*(∑ j ∈ range p.len, count p j)*penalty b
omit [Fintype H] in
theorem telescopic (gu : b.γ ≤ 1) (d : ℕ) :
    ∑ j ∈ range p.len, feeCap b d j ≤ extra b d := by
  unfold feeCap extra
  rw [sum_add_distrib,← sum_mul,← mul_sum]
  refine add_le_add ?_ le_rfl
  rw [← sum_range_sub b.R p.len, mul_sum]
  refine sum_le_sum fun j hj => ?_
  have bp := b.bp
  have z : p.left j-p.L j ≤ p.left 0 := by
    rw [Book.left,Book.left,p.empty,card_empty,Nat.cast_zero]
    linarith [Nat.cast_nonneg (α := ℝ) (p.past j).card,Nat.cast_nonneg (α := ℝ) (p.L j)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z (by unfold scale;positivity))
    (StarRunE.rise b gu j (mem_range.mp hj))
theorem totalCost (gu : b.γ ≤ 1) (hd : 1 ≤ d)
    (bd : ∀ j < p.len, Branch (p.ord j) d) :
    ∑ j ∈ range p.len, (sched b).c j ≤
      2*(∑ j ∈ range p.len, count p j)/b.D + extra b d := by
  refine le_trans (sum_le_sum fun i hi => payStep b gu hd i (mem_range.mp hi) (bd _ (mem_range.mp hi))) ?_
  simp only [sum_add_distrib,div_eq_mul_inv,← sum_mul,← mul_sum]
  exact add_le_add le_rfl (telescopic b gu d)
def priceBound (d : ℕ) := Real.exp (initRisk b + 4*(1+b.c)*(b.R p.len-b.R 0)) *
    (2*(∑ j ∈ range p.len, count p j)/b.D + extra b d) / size (pool p.start)^2
theorem tariff (gu : b.γ ≤ 1) (hd : 1 ≤ d)
    (bd : ∀ j < p.len, Branch (p.ord j) d)
    (first : p.parent 0 = none) (two : ∀ j < p.len, 0 < j → 2 ≤ p.L j) :
    (sched b).plan.price ≤ priceBound b d := by
  rw [Schedule.exactPrice]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  exact mul_le_mul (Real.exp_le_exp.mpr (totalRisk b gu first two)) (totalCost b gu hd bd)
    (sum_nonneg fun i _ => (sched b).cp i) (Real.exp_pos _).le
open StarConvert StarFive
theorem actual {p : ℕ → ℕ} {l K q : ℕ} {f : ℕ → Fin k}
    {G : SimpleGraph (Fin k)} {B : Finset (Fin k)}
    (u : Listing G B l f p) (deg : G.maxDegree ≤ d) (a : Calendar p d K (range l) (q+1))
    (J : H → Finset H) (W : Finset H) (v : H) (fit : l ≤ k) (room : l < W.card)
    (b : Budget (realBook a u.inj J W v fit room) T)
    (gu : b.γ ≤ 1) (hd : 1 ≤ d) (kp : 2 ≤ K) :
    (sched b).plan.price ≤ priceBound b d := by
  apply tariff b gu hd (fun j _ => realBranch u deg a J W v fit room j)
  · simp only [realBook,(a.first 0 (Nat.succ_pos _)).mpr rfl,if_true]
  exact fun j hj jp => kp.trans (later a j hj jp)
end
end StarRunF
namespace StarTogether
open StarWalk StarStop StarEdge StarBatch StarFlow StarPrefix StarLocal Finset Real
open scoped Classical
noncomputable section
variable {S V : Type} [Fintype S] [Fintype V]
    (K : ℕ → S → Law V) (U : ℕ → S → V → S) (s₀ : S)
    (ok : ℕ → S → V → Prop)
def trail : ℕ → S → Prop
  | 0, s => s = s₀
  | j+1, s => ∃ x v, trail j x ∧ 0 < (K j x).p v ∧ ok j x v ∧ U j x v = s
end
end StarTogether
namespace StarTogether
open StarWalk StarStop StarEdge StarBatch StarFlow StarPrefix StarLocal Finset Real
open scoped Classical
noncomputable section
variable {S H : Type} [Fintype S] [Fintype H] {b : ℕ}
  (q : Serial S H b)
  (ok : Equiv.Perm H → ℕ → Tape b (Hist S H) → Hist S H → Prop)
def complete (n : ℕ) (z : Z S H (Fin b)) :=
  trail (q.next z.1) StarWalk.write (fun _ => q.init) (ok z.1) n z.2
variable [Fintype (Equiv.Perm H)]
variable {U I : Type} [Fintype U] [Fintype I]
  (P : ℕ → U → Serial S H b) (F : ℕ → U → Z S H (Fin b) → U)
  (Y : I → U → ℝ) (R : U → ℝ) (s₀ : U)
  (req : ℕ → U → Equiv.Perm H → ℕ → Tape b (Hist S H) → Hist S H → Prop)
def clean := trail (Serial.outer P) (stop Y R F) s₀
  (fun j s z => bad Y R s ∨ complete (P j s) (req j s) b z)
end
end StarTogether
namespace StarTogether
open StarWalk StarStop StarEdge StarBatch StarFlow StarPrefix StarLocal Finset Real
open scoped Classical
noncomputable section
variable {S H : Type} [Fintype S] [Fintype H] {b : ℕ}
variable [Fintype (Equiv.Perm H)]
variable {U I : Type} [Fintype U] [Fintype I]
  (P : ℕ → U → Serial S H b) (F : ℕ → U → Z S H (Fin b) → U)
  (Y : I → U → ℝ) (R : U → ℝ) (s₀ : U)
  (req : ℕ → U → Equiv.Perm H → ℕ → Tape b (Hist S H) → Hist S H → Prop)
  (A : ∀ j s, Serial.Charges (P j s)) (V : H → U → ℝ)
open StarFlow.Serial
end
end StarTogether
namespace StarRunF
open StarFlow StarWalk StarStop StarState StarClock Finset StarFair StarLocal StarDebit StarRates
open scoped Classical
noncomputable section
variable {H I : Type} [Fintype H] {k d : ℕ} {p : Book H k} {T : I → Finset H} (b : Budget p T)
end
end StarRunF
namespace StarTogether
open StarWalk StarStop StarEdge StarBatch StarFlow StarPrefix StarLocal Finset Real
open scoped Classical
noncomputable section
open StarClock StarState StarFair StarDebit StarRunF
variable {H I : Type} [Fintype H] {k b d : ℕ}
structure Job (H I : Type) [Fintype H] (k d : ℕ) where
  p : Book H k
  T : I → Finset H
  budget : Budget p T
  hp : 0 < p.len
  gu : budget.γ ≤ 1
  hd : 1 ≤ d
  branch : ∀ j < p.len, Branch (p.ord j) d
  first : p.parent 0 = none
  later : ∀ j < p.len, 0 < j → 2 ≤ p.L j
abbrev Row (k : ℕ) (H : Type) := Hist (State k H) H
structure Group (H I : Type) [Fintype H] (k d b : ℕ) where
  init : Row k H
  job : Equiv.Perm H → Fin b → Tape b (Row k H) → Job H I k d
  len : Fin b → ℕ
  A : Fin b → Finset H
  c : Fin b → ℝ
  steps : ∀ σ i f, len i = (job σ i f).p.len
  inside : ∀ σ i f x, x ∈ pool (job σ i f).p.start → σ x ∈ A i
  price : ∀ σ i f, priceBound (job σ i f).budget d ≤ c i
namespace Group
variable (q : Group H I k d b)
def serial : Serial (State k H) H b where
  init := q.init
  tree := fun σ i f => (sched (q.job σ i f).budget).plan
  steps := q.len
  A := q.A
  c := q.c
  inside := q.inside
  price := by
    intro σ i f
    let a := q.job σ i f
    exact (tariff a.budget a.gu a.hd a.branch a.first a.later).trans (q.price σ i f)
def accepted (σ : Equiv.Perm H) (j : ℕ) (g : Tape b (Row k H)) (z : Row k H) :=
  ∀ h : j < b, ¬ fail (q.job σ ⟨j,h⟩ g).budget z
def good (j) (z) := complete q.serial q.accepted j z
variable [Fintype I]
end Group
end
end StarTogether
namespace StarTogether
open StarWalk StarStop StarEdge StarBatch StarFlow StarPrefix StarLocal Finset Real
open scoped Classical
noncomputable section
open StarState StarRunF
variable {U H I : Type} [Fintype H] [Fintype I] [Fintype U] [Nonempty H]
  [Fintype (Equiv.Perm H)] {k d b : ℕ}
  (Q : ℕ → U → Group H I k d b)
  (F : ℕ → U → Z (State k H) H (Fin b) → U)
  (J : U → H → Finset H) (M : H × H → U → ℝ)
  (γ : ℝ) (s₀ : U) (V : H → U → ℝ)
def family (j : ℕ) (s : U) := (Q j s).serial
def checks (j : ℕ) (s : U) := (Q j s).accepted
def valid := clean (family Q) F M (fun _ => γ) s₀ (checks Q)
end
end StarTogether
namespace StarSum
open Finset StarFair StarClock StarState StarLocal StarFive StarConvert
open scoped Classical
noncomputable section
variable {H I : Type} [Fintype H] {k l d K R q : ℕ} {p : ℕ → ℕ} {f : ℕ → Fin k}
theorem tailFleet (g α h n m C I : ℝ)
    (gp : 0 < g) (ap : 0 < α) (hp : 0 < h) (np : 0 < n) (mp : 0 < m)
    (mn : m ≤ n) (ip : I ≤ C*n^2) (large : 960*C < exponent g α h ^ 5*n) :
    I*(2*Real.exp (-(g^2)/(2*m*(h/(α*n))^2))) < 1/(4*n^2) := by
  let x := exponent g α h
  let y := g^2/(2*m*(h/(α*n))^2)
  have xp : 0 < x := by unfold x exponent;positivity
  have u : x*n ≤ y := by
    calc
      _ = g^2/(2*n*(h/(α*n))^2) := by unfold x exponent;field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have a := Real.pow_div_factorial_le_exp (x*n) (by positivity) 5
  norm_num [Nat.factorial] at a
  have v := a.trans (Real.exp_le_exp.mpr u)
  rw [neg_div,Real.exp_neg,← mul_assoc,← div_eq_mul_inv,div_lt_div_iff₀ (Real.exp_pos _) (by positivity),one_mul]
  change I*2*(4*n^2) < Real.exp y
  change 960*C < x^5*n at large
  linarith only [v,mul_lt_mul_of_pos_right large (pow_pos np 4),
    mul_le_mul_of_nonneg_right ip (sq_nonneg n)]
open StarHost
variable [Fintype I] {β γ α g u D : ℝ}
theorem fine (c : Book H k) (T : I → Finset H) (b : Fit c d K α)
    (a : Regime β γ α g u D) (num : Numeric d K R β γ α g 3 (size H))
    (many : 2880 < exponent g α (width d K)^5*size H)
    (sym : ∀ x y, y ∈ c.J x ↔ x ∈ c.J y)
    (deg : ∀ x, |frac univ (c.J x)-D| ≤ u)
    (co : ∀ x y, 3/2*γ+5*g ≤ frac univ (c.J x ∩ c.J y))
    (exc : size H-(pool c.start).card ≤ g*size H)
    (lists : Fintype.card I ≤ Fintype.card H ^ 2) :
    ∃ z : Budget c T, z.ref = (fun i => frac univ (sets c T i)) ∧
      z.R c.len ≤ 5*g ∧ z.R 0 = 2*g ∧ z.γ = γ ∧ z.β = β ∧ z.D = D ∧
      z.u = u ∧ z.B = 5*g ∧ z.c = width d K/(α*size H) ∧ (Fintype.card (Tests H I):ℝ)*
        (2*Real.exp (-(z.gap^2)/(2*c.len*z.c^2))) < 1/(4*size H^2) := by
  have n : 0 < size H := by exact_mod_cast b.pos.trans_le b.length
  have h : 0 < width d K := by unfold width;positivity
  have ap := a.ap
  have gp := a.gp
  have m (j) (hj : j < c.len) : α*size H ≤ c.left j :=
    (b.room j hj).trans (sub_le_self _ (Nat.cast_nonneg _))
  have z (j) (hj : j < c.len) : 0 < c.left j := (mul_pos ap n).trans_le (m j hj)
  have wp : 0 < (pool c.start).card := Nat.zero_lt_of_lt c.room
  let r := fun i => frac univ (sets c T i)
  let cost := fun j => 2*g + ∑ i ∈ range j, drift c i β γ
  let B : Budget c T := {
    ref := r
    D := D
    β := β
    γ := γ
    u := u
    B := 5*g
    K := fun j => ⌊3/2*γ*c.left j⌋₊
    R := cost
    c := width d K/(α*size H)
    gap := g
    sym := sym
    bp := a.bp
    gp := gp
    cp := by positivity
    margin := a.gap
    low := a.low
    flat := a.flat
    degree := deg
    code := by
      intro j hj
      have p := z j hj
      have t := num.rounding.trans (mul_le_mul_of_nonneg_left (m j hj) gp.le)
      refine ⟨by linarith [Nat.lt_floor_add_one (3/2*γ*c.left j)],fun x y => ?_⟩
      change _ ≤ (frac univ (c.J x ∩ c.J y)-5*g)*c.left j
      exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right
        (by linarith [co x y]) p.le)
    small := by
      intro j hj
      have bp := a.bp
      have s : 0 ≤ scale β := by unfold scale;positivity
      rw [← mul_div_assoc,div_le_iff₀ (z j hj)]
      linarith only [mul_le_mul_of_nonneg_right (pairs _ (b.high j hj)) s,
        num.small.trans (m j hj)]
    noise := fun j hj => div_le_div₀ h.le (b.high j hj) (mul_pos ap n) (b.room j hj)
    grow := by intro j _;unfold cost;rw [sum_range_succ];linarith
    bound := by
      intro j hj
      unfold cost
      linarith only [(prefixBound b ap num.kp β γ a.bp gp a.gu R j hj).trans num.drift]
    start := by
      intro i
      have w := (mask (pool c.start) (sets c T i) wp).trans ((div_le_iff₀ n).mpr exc)
      simp only [cost,range_zero,sum_empty,add_zero,r]
      linarith }
  refine ⟨B,rfl,B.bound _ le_rfl,by simp [B,cost],rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  have j : (Fintype.card (Tests H I):ℝ) ≤ 3*size H^2 := by
    simp only [Tests,Fintype.card_sum,Fintype.card_prod]
    have y : Fintype.card H + Fintype.card H * Fintype.card H + Fintype.card I ≤
        3*Fintype.card H^2 := by nlinarith
    exact_mod_cast y
  exact tailFleet g α _ (size H) _ 3 _ a.gap ap h n (by exact_mod_cast b.pos)
    (by exact_mod_cast b.length) j (by norm_num;exact many)
end
end StarSum
namespace StarSum
open Finset StarFair StarClock StarState StarLocal StarFive StarConvert
open scoped Classical
noncomputable section
variable {H I : Type} [Fintype H] {k l d K R q : ℕ} {p : ℕ → ℕ} {f : ℕ → Fin k}
end
end StarSum
namespace StarTogether
open StarWalk StarStop StarEdge StarBatch StarFlow StarPrefix StarLocal Finset Real
open scoped Classical
noncomputable section
open StarFive StarState StarHost StarClock StarFair StarSum StarDebit StarConvert StarRunF
variable {k d K R q n : ℕ} {H I : Type} [Fintype H] [Fintype I]
    {β γ α g u D : ℝ} {f : ℕ → Fin k} {p : ℕ → ℕ}
end
end StarTogether
namespace StarLimit
open Finset SimpleGraph StarBud
open scoped Classical
noncomputable section
variable {n k d : ℕ}
def stars (A : ℕ → Fin n) (h : ℕ → ℕ) (i : ℕ) : Finset (Sym2 (Label n)) :=
  insert s(.inr (i,0),.inl (A i))
    ((range (h i+1)).image (fun j => s(.inr (i,0),.inr (i,j+1))))
theorem cutCount (G : SimpleGraph (Fin k)) (t : G.IsTree) (C : SimpleGraph (Fin n))
    (g : Fin k ↪ Label n) (A : ℕ → Fin n) (h : ℕ → ℕ) (I : Finset ℕ)
    (hd : ∀ i ∈ I, h i ≤ d)
    (cover : ∀ e ∈ (G.map g).edgeSet, (∃ z ∈ C.edgeSet, e = Sym2.map Sum.inl z) ∨
      ∃ i ∈ I, Virtual A h i e) :
    k-1 ≤ C.edgeFinset.card + I.card*(d+2) := by
  let f : Sym2 (Fin n) → Sym2 (Label n) := Sym2.map Sum.inl
  have cap (i) (hi : i ∈ I) : (stars A h i).card ≤ d+2 := by
    unfold stars
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine card_image_le.trans ?_
    rw [card_range];have := hd i hi;omega
  have sub : G.edgeFinset.image g.sym2Map ⊆ C.edgeFinset.image f ∪ I.biUnion (stars A h) := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    have hit : g.sym2Map e ∈ (G.map g).edgeSet := by
      rw [SimpleGraph.edgeSet_map]
      exact ⟨e,mem_edgeFinset.mp he,rfl⟩
    rcases cover _ hit with ⟨z,hz,l⟩|⟨i,hi,l⟩
    · exact mem_union_left _ (mem_image.mpr ⟨z,mem_edgeFinset.mpr hz,l.symm⟩)
    apply mem_union_right
    refine mem_biUnion.mpr ⟨i,hi,?_⟩
    rcases l with ⟨j,hj,e⟩|e
    · exact mem_insert_of_mem (mem_image.mpr ⟨j,mem_range.mpr hj,e.symm⟩)
    exact mem_insert.mpr (Or.inl e)
  have a := (card_le_card sub).trans (card_union_le _ _)
  rw [card_image_of_injective _ g.sym2Map.injective] at a
  have z := t.card_edgeFinset
  rw [Fintype.card_fin] at z
  rw [show k-1 = G.edgeFinset.card by omega]
  refine a.trans (Nat.add_le_add card_image_le (card_biUnion_le.trans ?_))
  simpa using sum_le_sum cap
end
end StarLimit
namespace StarLimit
open Finset SimpleGraph StarBud
open scoped Classical
noncomputable section
variable {n k d : ℕ}
end
end StarLimit
namespace StarLimit
open Finset SimpleGraph StarBud
open scoped Classical
noncomputable section
variable {n d : ℕ}
end
end StarLimit
namespace StarPins
open StarWalk StarEdge Finset StarBud StarFive
open scoped Classical
noncomputable section
variable {k r : ℕ} {H : Type} [Fintype H] {G : SimpleGraph (Fin k)} {J : H → Finset H}
 {B : Finset (Fin k)} {W : Finset H} {a w : Fin k}
def matchOn (S : Finset (Fin k)) (f g : Fin k → H) := ∀ x ∈ S, g x = f x
def Spread (p : Law (Fin k → H)) (B : Finset (Fin k)) (a w : Fin k) (r : ℕ) :=
  ∀ S ⊆ B, a ∉ S → w ∉ S → ∀ f, mass p.p (matchOn S f) ≤ (1/(r:ℝ))^S.card
theorem grow {p : Law (Fin k → H)} (sp : Spread p B a w r) {v : Fin k}
    (rp : 0 < r)
    (U : (Fin k → H) → Finset H) (room : ∀ g, 0 < p.p g → r ≤ (U g).card)
    (d : H) :
    ∃ q : Law (Fin k → H), Spread q (insert v B) a w r ∧
      ∀ y, 0 < q.p y → ∃ g z, 0 < p.p g ∧ z ∈ U g ∧ Function.update g v z = y := by
  let K := fun g => if h : 0 < p.p g then uniform (U g) (card_pos.mp (rp.trans_le (room g h))) else pureLaw d
  let F := fun (g : Fin k → H) (z : H) => Function.update g v z
  let q := advance p K F
  refine ⟨q,?_,?_⟩
  · intro S sub ha hw f
    have subs : S.erase v ⊆ B := by
      intro x hx
      exact (mem_insert.mp (sub (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
    let t : ℝ := if v ∈ S then 1/(r:ℝ) else 1
    have tp : 0 ≤ t := by unfold t;split <;> positivity
    have splitCard : (1/(r:ℝ))^S.card = (1/(r:ℝ))^(S.erase v).card*t := by
      by_cases e : v ∈ S
      · simp only [t,if_pos e,← card_erase_add_one e,pow_succ]
      simp [t,e]
    rw [splitCard]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (sp _ subs
      (fun h => ha (mem_of_mem_erase h)) (fun h => hw (mem_of_mem_erase h)) f) tp)
    unfold q
    rw [mass_mean,transition]
    unfold mean
    rw [mass,sum_mul]
    refine sum_le_sum fun g _ => ?_
    rcases (p.pos g).eq_or_lt with e|e
    · simp [← e]
    by_cases ok : matchOn (S.erase v) f g
    · rw [if_pos ok]
      apply mul_le_mul_of_nonneg_left _ e.le
      by_cases h : v ∈ S
      · have z : (K g).p (f v) ≤ t := by
          simp only [K,dif_pos e,uniform,t,if_pos h]
          split
          · exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast room g e)
          positivity
        refine le_trans ?_ z
        have id : (K g).p (f v) = ∑ x, if x = f v then (K g).p x else 0 := by simp
        rw [id]
        apply sum_le_sum
        intro x _
        dsimp only
        split
        · rename_i l
          have id : x = f v := by simpa [F] using l v h
          subst x;simp
        split <;> simp [(K g).pos]
      simp only [t,if_neg h]
      conv_rhs => rw [← (K g).total]
      refine sum_le_sum fun x _ => ?_
      split <;> simp [(K g).pos]
    have no (x : H) : ¬matchOn S f (F g x) := by
      intro h
      apply ok
      intro i hi
      simpa [F,(mem_erase.mp hi).1] using h i (mem_erase.mp hi).2
    simp [ok,no]
  intro y hy
  obtain ⟨g,z,u,l,e⟩ := StarFlow.stepWitness p K F y hy
  refine ⟨g,z,u,?_,e⟩
  by_contra h
  simp [K,u,uniform,h] at l
end
end StarPins
namespace StarPins
open StarWalk StarEdge Finset StarBud StarFive
open scoped Classical
noncomputable section
variable {k r : ℕ} {H : Type} [Fintype H] {G : SimpleGraph (Fin k)} {J : H → Finset H}
 {B : Finset (Fin k)} {W : Finset H} {a w : Fin k}
omit [Fintype H] in
theorem insertAt (sym : ∀ x y, y ∈ J x ↔ x ∈ J y) {g : Fin k → H} (u : Placed G B J W g)
    (v : Fin k) (out : v ∉ B) (A : Finset H) (sub : A ⊆ W) (z : H) (hz : z ∈ A) (free : z ∉ B.image g)
    (ok : ∀ w ∈ B, G.Adj w v → A ⊆ J (g w)) :
    Placed G (insert v B) J W (Function.update g v z) ∧ ∀ y ∈ B, Function.update g v z y = g y := by
  let l := Function.update g v z
  have old (y) (h : y ∈ B) : l y = g y := Function.update_of_ne
    (show y ≠ v from fun e => out (e ▸ h)) _ _
  have atv : l v = z := Function.update_self _ _ _
  have fresh (y) (h : y ∈ B) : l y ≠ l v := by
    rw [old _ h,atv]
    exact fun e => free (mem_image.mpr ⟨y,h,e⟩)
  change Placed G (insert v B) J W l ∧ ∀ y ∈ B, l y = g y
  refine ⟨⟨?_,?_,?_⟩,old⟩
  · intro x his y hjs e
    rcases mem_insert.mp his with rfl|hx <;> rcases mem_insert.mp hjs with rfl|hy
    · rfl
    · exact (fresh y hy e.symm).elim
    · exact (fresh x hx e).elim
    exact u.inj hx hy (by rwa [old _ hx,old _ hy] at e)
  · intro y hjs
    rcases mem_insert.mp hjs with rfl|hy
    · rw [atv];exact sub hz
    rw [old _ hy];exact u.inside _ hy
  intro x his y hjs e
  rcases mem_insert.mp his with rfl|hx <;> rcases mem_insert.mp hjs with rfl|hy
  · exact (e.ne rfl).elim
  · rw [sym,old _ hy,atv];exact ok _ hy e.symm hz
  · rw [old _ hx,atv];exact ok _ hx e hz
  rw [old _ hx,old _ hy];exact u.edges _ hx _ hy e
end
end StarPins
namespace StarPins
open Finset StarBud StarFive StarWalk StarSum StarState StarClock StarLocal StarFair StarHost
open scoped Classical
noncomputable section
variable {n k d m r K L : ℕ} {g δ : ℝ} {G : SimpleGraph (Fin k)}
end
end StarPins
namespace StarPins
open Finset StarBud StarFive StarWalk StarSum StarState StarClock StarLocal StarFair StarHost
open scoped Classical
noncomputable section
variable {n k d m r K L : ℕ} {g δ : ℝ} {G : SimpleGraph (Fin k)}
open SimpleGraph
variable {I : Finset ℕ}
end
end StarPins
namespace StarPins
open Finset StarBud StarEdge StarWalk SimpleGraph
open scoped Classical
noncomputable section
variable {n k d r : ℕ} {G : SimpleGraph (Fin k)} {B : Finset (Fin k)}
  {a w : Fin k} {X Y : Fin n} {P : Law (Fin k → Fin n)}
theorem point (sp : Spread P B a w r) (i) (hi : i ∈ B) (o : i ∉ ({a,w} : Finset (Fin k))) (x) :
    mass P.p (fun f => f i = x) ≤ 1/(r:ℝ) := by
  simp only [mem_insert,mem_singleton,not_or] at o
  rw [show (fun f : Fin k → Fin n => f i = x) = matchOn {i} (fun _ => x) by ext; simp [matchOn]]
  simpa only [card_singleton,pow_one] using sp {i} (by simpa) (by simp [Ne.symm o.1]) (by simp [Ne.symm o.2]) (fun _ => x)
def cost (r : ℕ) (X Y x : Fin n) : ℝ := if x = X ∨ x = Y then 1/(r:ℝ) else 0
end
end StarPins
namespace StarPins
open Finset StarBud StarEdge StarWalk SimpleGraph
open scoped Classical
noncomputable section
variable {n k d r : ℕ} {G : SimpleGraph (Fin k)} {B : Finset (Fin k)}
  {a w : Fin k} {X Y : Fin n} {P : Law (Fin k → Fin n)}
def arcs (G : SimpleGraph (Fin k)) :=
  (univ : Finset (Fin k × Fin k)).filter fun z => G.Adj z.1 z.2
end
end StarPins
namespace StarLink
open Finset SimpleGraph StarBud
open scoped Classical
noncomputable section
variable {k n d L : ℕ}
def Literal : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ η : ℝ, 0 < η → η ≤ 1/1000 →
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n →
  ∀ (G : SimpleGraph (Fin n)) (S : Finset ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)),
  S ⊆ Finset.Icc 2 n → 7*n/8 ≤ S.card →
  (∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d) →
  let p := ((n.choose 2 - ∑ k ∈ S, (k-1) : ℕ) : ℝ) / n.choose 2
  1/40 ≤ p → p ≤ 1/10 →
  (∀ v, |(G.degree v : ℝ) - (1-p+3/2*η)*n| ≤ η^2*n) →
  ∃ (u : ℕ → Fin n) (C : S → SimpleGraph (Fin n)) (D : SimpleGraph (Fin n)) (L : ℕ)
    (A W : ℕ → Finset (Fin n)) (h : ℕ → ℕ),
  let K := ⨆ k : S, C k
  (∀ v, ∃ i < n, u i = v) ∧ (∀ i < n, ∀ j < n, u i = u j → i = j) ∧
  (∀ i < n-1, u i ∈ A i ∧ u (i+1) ∈ A i) ∧
  K ≤ G ∧ D ≤ G ∧ Disjoint K.edgeSet D.edgeSet ∧
  (∀ v, ((G \ K).degree v : ℝ) ≤ 8*η*n) ∧
  (100*(d+3) ≤ L ∧ 1000*(d+3)*n ≤ L^2 ∧
  (∀ v, 40*((Finset.range (n-1)).filter fun i => v ∈ A i).card ≤ L) ∧
  ∀ i < n-1, (A i).card = 3 ∧ h i ≤ d ∧ Disjoint (A i) (W i) ∧
    L ≤ ((W i).filter fun w => ∀ v ∈ A i, D.Adj w v).card ∧
    ∀ v ∈ W i, L ≤ ((W i).filter (D.Adj v)).card) ∧
  let V := Fin n ⊕ ℕ × ℕ
  let B := fun i => insert (u i) (insert (u (i+1)) (W i))
  ∃ (o : ℕ → S) (g : (k : S) → Fin k → V),
  (∀ k, Function.Injective (g k)) ∧
  (∀ k v i j, g k v = .inr (i,j) → i < n-1 ∧ j < h i + 2 ∧ o i = k) ∧
  (∀ i < n-1, ∀ v w, g (o i) v = .inl w → w ∉ B i) ∧
  (∀ i j, i < j → j < n-1 → o i = o j → Disjoint (B i) (B j)) ∧
  (∀ k l : S, (k : ℕ) < (l : ℕ) →
   Disjoint (C k).edgeSet (C l).edgeSet) ∧
  ∀ (k : S) e, e ∈ ((T k).map (g k)).edgeSet ↔
   (∃ z ∈ (C k).edgeSet, e = Sym2.map Sum.inl z) ∨
   ∃ i < n-1, o i = k ∧ ((∃ j < h i+1, e = s(.inr (i,0), .inr (i,j+1))) ∨
    ∃ v ∈ A i, v ≠ u i ∧ v ≠ u (i+1) ∧ e = s(.inr (i,0), .inl v))
def Result (d : ℕ) (η : ℝ) (n : ℕ) (G : SimpleGraph (Fin n)) (S : Finset ℕ)
    (T : ∀ k, SimpleGraph (Fin k)) : Prop :=
  ∃ (u : ℕ → Fin n) (C : S → SimpleGraph (Fin n)) (D : SimpleGraph (Fin n)) (L : ℕ)
    (A W : ℕ → Finset (Fin n)) (h : ℕ → ℕ),
  let K := ⨆ k : S, C k
  (∀ v, ∃ i < n, u i = v) ∧ (∀ i < n, ∀ j < n, u i = u j → i = j) ∧
  (∀ i < n-1, u i ∈ A i ∧ u (i+1) ∈ A i) ∧
  K ≤ G ∧ D ≤ G ∧ Disjoint K.edgeSet D.edgeSet ∧
  (∀ v, ((G \ K).degree v : ℝ) ≤ 8*η*n) ∧
  (100*(d+3) ≤ L ∧ 1000*(d+3)*n ≤ L^2 ∧
  (∀ v, 40*((Finset.range (n-1)).filter fun i => v ∈ A i).card ≤ L) ∧
  ∀ i < n-1, (A i).card = 3 ∧ h i ≤ d ∧ Disjoint (A i) (W i) ∧
    L ≤ ((W i).filter fun w => ∀ v ∈ A i, D.Adj w v).card ∧
    ∀ v ∈ W i, L ≤ ((W i).filter (D.Adj v)).card) ∧
  let V := Fin n ⊕ ℕ × ℕ
  let B := fun i => insert (u i) (insert (u (i+1)) (W i))
  ∃ (o : ℕ → S) (g : (k : S) → Fin k → V),
  (∀ k, Function.Injective (g k)) ∧
  (∀ k v i j, g k v = .inr (i,j) → i < n-1 ∧ j < h i + 2 ∧ o i = k) ∧
  (∀ i < n-1, ∀ v w, g (o i) v = .inl w → w ∉ B i) ∧
  (∀ i j, i < j → j < n-1 → o i = o j → Disjoint (B i) (B j)) ∧
  (∀ k l : S, (k : ℕ) < (l : ℕ) →
   Disjoint (C k).edgeSet (C l).edgeSet) ∧
  ∀ (k : S) e, e ∈ ((T k).map (g k)).edgeSet ↔
   (∃ z ∈ (C k).edgeSet, e = Sym2.map Sum.inl z) ∨
   ∃ i < n-1, o i = k ∧ ((∃ j < h i+1, e = s(.inr (i,0), .inr (i,j+1))) ∨
    ∃ v ∈ A i, v ≠ u i ∧ v ≠ u (i+1) ∧ e = s(.inr (i,0), .inl v))
theorem slots {G : SimpleGraph (Fin k)} {B : Finset (Fin k)} {I : Finset ℕ}
    {c a : ℕ → Fin k} {f : Fin k → Fin n} {g : Fin k ↪ Label n} {h : ℕ → ℕ}
    (b : Carve G B I c a) (m : Matches f g G B I c a)
    (cnt : ∀ i ∈ I, (leaves G (c i) (a i)).card = h i+1)
    (v i j) (e : g v = .inr (i,j)) : i ∈ I ∧ j < h i + 2 := by
  by_cases hv : v ∈ B
  · rw [m.1 _ hv] at e;contradiction
  rw [b.core] at hv;push Not at hv
  obtain ⟨u,hu,t⟩ := hv
  rw [m.2 u hu v t] at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj e)
  refine ⟨hu,?_⟩
  rcases mem_insert.mp t with e|e
  · rw [e,StarBud.center];omega
  obtain ⟨j,l,y⟩ := number G c a u v e
  rw [cnt u hu] at l;omega
theorem charge {S : Finset ℕ} (G : SimpleGraph (Fin n)) (C : S → SimpleGraph (Fin n))
    (sub : ∀ i, C i ≤ G) (sep : ∀ i j : S, i.val < j.val → Disjoint (C i).edgeSet (C j).edgeSet)
    (x : Fin n) :
    (G \ ⨆ i, C i).degree x + ∑ i, (C i).degree x = G.degree x := by
  let A := fun i => (C i).neighborFinset x
  have dis (i j : S) (lt : i.val < j.val) : Disjoint (A i) (A j) := by
    refine disjoint_left.mpr fun y u v => ?_
    have s₁ : s(x,y) ∈ (C i).edgeSet := (((C i).mem_neighborFinset _ _).mp u)
    have s₂ : s(x,y) ∈ (C j).edgeSet := (((C j).mem_neighborFinset _ _).mp v)
    exact Set.disjoint_left.mp (sep i j lt) s₁ s₂
  have pw : (↑(univ : Finset S) : Set S).PairwiseDisjoint A := by
    intro i _ j _ ne
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun e => ne (Subtype.ext e)) with l|l
    · exact dis i j l
    exact (dis j i l).symm
  have eq : (⨆ i, C i).neighborFinset x = univ.biUnion A := by
    ext y
    simp [A,iSup_adj]
  have lo : (⨆ i, C i).neighborFinset x ⊆ G.neighborFinset x := by
    intro y h
    rw [mem_neighborFinset,iSup_adj] at h
    obtain ⟨i,u⟩ := h
    exact (G.mem_neighborFinset _ _).mpr (sub i u)
  have b := card_sdiff_add_card_eq_card lo
  rw [← neighborFinset_sdiff,card_neighborFinset_eq_degree,eq,card_biUnion pw,
    card_neighborFinset_eq_degree] at b
  simpa only [A,card_neighborFinset_eq_degree] using b
end
end StarLink
namespace StarLink
open Finset SimpleGraph StarBud
open scoped Classical
noncomputable section
variable {n d : ℕ} {η : ℝ} {S : Finset ℕ} {G : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)}
structure Supply (d : ℕ) (G : SimpleGraph (Fin n)) (S : Finset ℕ) where
  u : ℕ → Fin n
  onto : ∀ v, ∃ i < n, u i = v
  inj : ∀ i < n, ∀ j < n, u i = u j → i = j
  a : ℕ → Fin n
  D : SimpleGraph (Fin n)
  sub : D ≤ G
  L : ℕ
  big : 100*(d+3) ≤ L
  quad : 1000*(d+3)*n ≤ L^2
  Z : ℕ → Finset (Fin n)
  o : ℕ → S
  load : ∀ v, 40*((range (n-1)).filter fun i => v ∈ ({u i,u (i+1),a i} : Finset _)).card ≤ L
  room : ∀ i < n-1, let A := ({u i,u (i+1),a i} : Finset _)
    A.card = 3 ∧ Disjoint A (Z i) ∧ L ≤ ((Z i).filter fun w => ∀ v ∈ A, D.Adj w v).card ∧
    ∀ v ∈ Z i, L ≤ ((Z i).filter (D.Adj v)).card
  sep : ∀ i j, i < j → j < n-1 → o i = o j →
    Disjoint (insert (u i) (insert (u (i+1)) (Z i))) (insert (u j) (insert (u (j+1)) (Z j)))
def Supply.I (R : Supply d G S) (j : S) := (range (n-1)).filter fun i => R.o i = j
def Supply.mask (R : Supply d G S) (i : ℕ) := insert (R.u i) (insert (R.u (i+1)) (R.Z i))
structure Cores (R : Supply d G S) (T : ∀ k, SimpleGraph (Fin k)) where
  B : ∀ j : S, Finset (Fin j)
  c : ∀ j : S, ℕ → Fin j
  a : ∀ j : S, ℕ → Fin j
  f : ∀ j : S, Fin j → Fin n
  carve : ∀ j : S, Carve (T j) (B j) (R.I j) (c j) (a j)
  inj : ∀ j, Set.InjOn (f j) ↑(B j)
  atA : ∀ j, ∀ i ∈ R.I j, f j (a j i) = R.a i
  avoid : ∀ j, ∀ i ∈ R.I j, ∀ x ∈ B j, f j x ∉ R.mask i
variable {R : Supply d G S}
def Cores.C (P : Cores R T) (j : S) := physical (T j) (P.B j) (P.f j)
def Paid (P : Cores R T) (η : ℝ) :=
  (∀ j, P.C j ≤ G \ R.D) ∧
  (∀ j l : S, j.val < l.val → Disjoint (P.C j).edgeSet (P.C l).edgeSet) ∧
  ∀ x, (G.degree x:ℝ) ≤ (∑ j, ((P.C j).degree x:ℝ)) + 8*η*n
theorem third {x y v : Fin n} (h : ({x,y,v} : Finset _).card = 3) :
    v ≠ x ∧ v ≠ y := by
  constructor
  · rintro rfl
    have b := card_insert_le y ({v} : Finset _)
    rw [insert_eq_of_mem (by simp : v ∈ ({y,v} : Finset _))] at h
    simp only [card_singleton] at b;omega
  rintro rfl
  have b := card_insert_le x ({v} : Finset _)
  rw [insert_eq_of_mem (mem_singleton_self v)] at h
  simp only [card_singleton] at b;omega
theorem assemble (P : Cores R T) (deg : ∀ k ∈ S, (T k).maxDegree ≤ d)
    (paid : Paid P η) : Result d η n G S T := by
  let h := fun i => (leaves (T (R.o i)) (P.c (R.o i) i) (P.a (R.o i) i)).card-1
  have cnt (j : S) (i) (hi : i ∈ R.I j) :
      (leaves (T j) (P.c j i) (P.a j i)).card = h i + 1 ∧ h i ≤ d := by
    obtain ⟨p,hp,u,_,_⟩ := ((P.carve j).bud i hi).size (deg j j.property)
    have e := (mem_filter.mp hi).2
    subst j
    unfold h;omega
  choose g m using fun j => (P.carve j).label (P.f j) (P.inj j)
  let A := fun i => ({R.u i,R.u (i+1),R.a i} : Finset _)
  obtain ⟨sub,dis,load⟩ := paid
  have incl (j) : P.C j ≤ G := fun _ _ e => (sub j e).1
  refine ⟨R.u,P.C,R.D,R.L,A,R.Z,h,R.onto,R.inj,fun i _ => by simp [A],
    iSup_le incl,R.sub,?_,?_,⟨R.big,R.quad,R.load,?_⟩,R.o,fun j => g j,
    fun j => (g j).injective,?_,?_,R.sep,dis,?_⟩
  · refine Set.disjoint_left.mpr fun e he u => ?_
    rw [edgeSet_iSup,Set.mem_iUnion] at he
    obtain ⟨j,v⟩ := he
    induction e using Sym2.inductionOn with
    | _ x y => exact (sub j (show (P.C j).Adj x y from v)).2 u
  · intro x
    have eq : (((G \ ⨆ i, P.C i).degree x):ℝ) + (∑ i, ((P.C i).degree x:ℝ)) = G.degree x := by
      exact_mod_cast charge G P.C incl dis x
    linarith [load x]
  · intro i hi
    obtain ⟨c,b,u,v⟩ := R.room i hi
    exact ⟨c,(cnt (R.o i) i (by simp [Supply.I,hi])).2,b,u,v⟩
  · intro j v i l e
    obtain ⟨hi,t⟩ := slots (P.carve j) (m j) (fun i u => (cnt j i u).1) v i l e
    exact ⟨mem_range.mp (mem_filter.mp hi).1,t,(mem_filter.mp hi).2⟩
  · intro i hi v x e
    change g (R.o i) v = .inl x at e
    by_cases hv : v ∈ P.B (R.o i)
    · rw [(m _).1 _ hv] at e
      rw [← Sum.inl.inj e]
      exact P.avoid _ i (by simp [Supply.I,hi]) v hv
    rw [(P.carve _).core] at hv
    push Not at hv
    obtain ⟨u,hu,t⟩ := hv
    rw [(m _).2 u hu v t] at e;contradiction
  intro j e
  rw [exactEdges (P.carve j) (m j) (P.atA j) (fun i u => (cnt j i u).1)]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨i,hi,z⟩
    obtain ⟨l,q⟩ := mem_filter.mp hi
    have b := mem_range.mp l
    have t := third (R.room i b).1
    refine ⟨i,b,q,?_⟩
    exact z.imp_right fun r => ⟨_,by simp [A],t.1,t.2,r⟩
  rintro ⟨i,hi,eq,z⟩
  refine ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,eq⟩,?_⟩
  rcases z with z|⟨v,hv,p,q,e⟩
  · exact .inl z
  simp [A,p,q] at hv
  exact .inr (hv ▸ e)
end
end StarLink
namespace StarLink
open Finset SimpleGraph StarBud
open scoped Classical
noncomputable section
variable {n d : ℕ} {η : ℝ} {S : Finset ℕ} {G : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)}
open StarEarly
structure Start (d q : ℕ) (G : SimpleGraph (Fin n)) (S : Finset ℕ)
    (T : ∀ k, SimpleGraph (Fin k)) where
  R : Supply d G S
  size : R.L = n/(768*q)
  small : ∀ x, q*R.D.degree x ≤ n
  masks : ∀ i < n-1, (R.mask i).card ≤ 6*R.L+2
  safe : ∀ i j, i < j → j < n-1 → R.o i = R.o j →
    Disjoint (insert (R.a i) (R.mask i)) (insert (R.a j) (R.mask j))
  owners : ∀ i, n/32 ≤ (R.o i).val ∧ (R.o i).val ≤ 2*n/3 ∧
    (R.o i).val ∉ front S n (n/q/d)
  few : ∀ j, (R.I j).card ≤ 2
  F : ℕ → SimpleGraph (Fin n)
  pre : ∀ i ∈ front S n (n/q/d), (∃ f : Fin i ↪ Fin n, F i = (T i).map f) ∧ F i ≤ G \ R.D
  dis : ∀ i ∈ front S n (n/q/d), ∀ j ∈ front S n (n/q/d), i ≠ j →
    Disjoint (F i).edgeSet (F j).edgeSet
  cost : ∀ x, ((front S n (n/q/d)).biUnion fun i => line (F i) x).card ≤ n/q
  slack : ∀ i ∈ S, i ∉ front S n (n/q/d) → i + n/q/d ≤ n
def threshold (d q : ℕ) := max ((200000*d)^2) (4000*(d+3)*(768*q)^2)
theorem lengths (q : ℕ) (qp : 20000 ≤ q) (hn : threshold d q ≤ n) :
    600 ≤ n/(768*q) ∧ 100*(d+3) ≤ n/(768*q) ∧ 1000*(d+3)*n ≤ (n/(768*q))^2 := by
  let b := 768*q
  have bp : 1 ≤ b := by unfold b;omega
  have big : 4000*(d+3)*b^2 ≤ n := (max_le_iff.mp hn).2
  have twice : 2*b ≤ n := calc
    _ ≤ 4000*(d+3)*b := Nat.mul_le_mul_right b (by omega)
    _ ≤ _ := le_trans (Nat.mul_le_mul_left _ (by nlinarith : b ≤ b^2)) big
  have l : 1000*(d+3) ≤ n/b := by
    rw [Nat.le_div_iff_mul_le bp]
    exact le_trans (Nat.mul_le_mul (by omega : 1000*(d+3) ≤ 4000*(d+3)) (by nlinarith : b ≤ b^2)) big
  change 600 ≤ n/b ∧ 100*(d+3) ≤ n/b ∧ 1000*(d+3)*n ≤ (n/b)^2
  refine ⟨by omega,by omega,?_⟩
  have h : n ≤ 2*(n/b)*b := by
    have a := Nat.mod_add_div n b
    rw [mul_comm b] at a
    rw [mul_assoc]
    have z := Nat.mod_lt n bp
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 4*b^2 by positivity)
  calc
    _ = 4000*(d+3)*b^2*n := by ring
    _ ≤ n*n := Nat.mul_le_mul_right _ big
    _ ≤ (2*(n/b)*b)*(2*(n/b)*b) := Nat.mul_le_mul h h
    _ = _ := by ring
end
end StarLink
namespace StarLink
open Finset SimpleGraph StarBud
open scoped Classical
noncomputable section
variable {n d : ℕ} {η : ℝ} {S : Finset ℕ} {G : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)}
open StarEarly
def missing {k : ℕ} (G : SimpleGraph (Fin k)) (B : Finset (Fin k)) (f : Fin k → Fin n)
    (d : ℕ) (x : Fin n) := d - (physical G B f).degree x
theorem physicalDegree {k : ℕ} (H : SimpleGraph (Fin k)) (B : Finset (Fin k))
    (f : Fin k → Fin n) (inj : Set.InjOn f ↑B) (deg : H.maxDegree ≤ d)
    (x : Fin n) : (physical H B f).degree x ≤ d := by
  rw [← card_neighborFinset_eq_degree]
  by_cases h : ∃ i ∈ B, f i = x
  · obtain ⟨i,u,rfl⟩ := h
    have sub : (physical H B f).neighborFinset (f i) ⊆ (H.neighborFinset i).image f := by
      intro y hy
      obtain ⟨_,v,hv,w,hw,e,z,rfl⟩ := ((physical H B f).mem_neighborFinset _ _).mp hy
      obtain rfl := inj hv u z
      exact mem_image.mpr ⟨w,(H.mem_neighborFinset _ _).mpr e,rfl⟩
    exact (card_le_card sub).trans (card_image_le.trans (by
      rw [card_neighborFinset_eq_degree];exact (H.degree_le_maxDegree i).trans deg))
  have eq : (physical H B f).neighborFinset x = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
    obtain ⟨_,v,hv,_,_,_,z,_⟩ := ((physical H B f).mem_neighborFinset _ _).mp hy
    exact h ⟨v,hv,z⟩
  simp [eq]
variable {R : Supply d G S}
def Cores.loss (P : Cores R T) (j : S) (x : Fin n) :=
  missing (T j) (P.B j) (P.f j) d x
theorem debit (P : Cores R T) (deg : ∀ k ∈ S, (T k).maxDegree ≤ d) (x : Fin n) :
    (∑ j, (P.loss j x:ℝ)) + (∑ j, ((P.C j).degree x:ℝ)) = S.card*(d:ℝ) := by
  rw [← sum_add_distrib]
  calc
    _ = ∑ _j : S, (d:ℝ) := by
      apply sum_congr rfl
      intro j _
      exact_mod_cast Nat.sub_add_cancel (physicalDegree (T j) (P.B j) (P.f j) (P.inj j) (deg j j.property) x)
    _ = _ := by simp
def Continue {q : ℕ} (U : Start d q G S T) (η : ℝ) :=
  ∃ P : Cores U.R T,
    (∀ j : S, j.val ∈ front S n (n/q/d) → P.C j = U.F j) ∧
    (∀ j : S, j.val ∉ front S n (n/q/d) → P.C j ≤ G \ U.R.D ∧
      ∀ i ∈ front S n (n/q/d), Disjoint (P.C j).edgeSet (U.F i).edgeSet) ∧
    (∀ j l : S, j.val < l.val → j.val ∉ front S n (n/q/d) → l.val ∉ front S n (n/q/d) →
      Disjoint (P.C j).edgeSet (P.C l).edgeSet) ∧
    ∀ x, (∑ j, (P.loss j x:ℝ)) ≤ S.card*(d:ℝ) - G.degree x + 8*η*n
theorem complete {q : ℕ} (U : Start d q G S T) (deg : ∀ k ∈ S, (T k).maxDegree ≤ d)
    (ok : Continue U η) : Result d η n G S T := by
  obtain ⟨P,pre,later,sep,low⟩ := ok
  apply assemble P deg
  refine ⟨?_,?_,fun x => by linarith [debit P deg x,low x]⟩
  · intro j
    by_cases h : j.val ∈ front S n (n/q/d)
    · rw [pre _ h];exact (U.pre _ h).2
    exact (later j h).1
  intro j l lt
  by_cases h : j.val ∈ front S n (n/q/d)
  · rw [pre _ h]
    by_cases t : l.val ∈ front S n (n/q/d)
    · rw [pre _ t];exact U.dis _ h _ t lt.ne
    exact ((later _ t).2 _ h).symm
  by_cases t : l.val ∈ front S n (n/q/d)
  · rw [pre _ t];exact (later _ h).2 _ t
  exact sep _ _ lt h t
def Tail : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ η : ℝ, 0 < η → η ≤ 1/1000 →
  ∃ q N : ℕ, 20000 ≤ q ∧ ∀ n : ℕ, N ≤ n → 0 < n →
  ∀ (G : SimpleGraph (Fin n)) (S : Finset ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)),
  S ⊆ Finset.Icc 2 n → 7*n/8 ≤ S.card →
  (∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d) →
  let p := ((n.choose 2 - ∑ k ∈ S, (k-1) : ℕ) : ℝ) / n.choose 2
  1/40 ≤ p → p ≤ 1/10 →
  (∀ v, |(G.degree v : ℝ) - (1-p+3/2*η)*n| ≤ η^2*n) →
  ∀ U : Start d q G S T, Continue U η
end
end StarLink
namespace StarLink
open Finset SimpleGraph StarBud
open scoped Classical
noncomputable section
variable {n d : ℕ} {η : ℝ} {S : Finset ℕ} {G : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)}
open StarPins StarWalk StarSum StarLocal StarEdge StarFive StarState StarHost StarFair StarClock
variable {q k : ℕ}
theorem trims (U : Start d q G S T) (qp : 20000 ≤ q) (j : S) :
    (∀ i ∈ U.R.I j, U.R.a i ∈ free (U.R.I j) U.R.mask) ∧
    Set.InjOn U.R.a ↑(U.R.I j) ∧
    1000*((U.R.I j).biUnion U.R.mask).card ≤ n := by
  have sep (i l) (hi : i ∈ U.R.I j) (hl : l ∈ U.R.I j) (e : i < l) :=
    U.safe i l e (mem_range.mp (mem_filter.mp hl).1) ((mem_filter.mp hi).2.trans (mem_filter.mp hl).2.symm)
  have out (i) (hi : i ∈ U.R.I j) : U.R.a i ∉ U.R.mask i := by
    obtain ⟨c,u,_,_⟩ := U.R.room i (mem_range.mp (mem_filter.mp hi).1)
    obtain ⟨x,y⟩ := third c
    have b : U.R.a i ∉ U.R.Z i := disjoint_left.mp u (by simp)
    simp [Supply.mask,x,y,b]
  obtain ⟨v,a⟩ := available out sep
  refine ⟨v,a,?_⟩
  have m : ((U.R.I j).biUnion U.R.mask).card ≤ 2*(6*U.R.L+2) := calc
    _ ≤ ∑ i ∈ U.R.I j, (U.R.mask i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ U.R.I j, (6*U.R.L+2) :=
      sum_le_sum fun i h => U.masks i (mem_range.mp (mem_filter.mp h).1)
    _ = (U.R.I j).card * (6*U.R.L+2) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (U.few j)
  have z : 768*20000*U.R.L ≤ n := by
    rw [U.size]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ qp)) (Nat.mul_div_le n _)
  have b := U.R.big
  omega
def WindowLaw (H : SimpleGraph (Fin k)) (I : Finset ℕ) (A : ℕ → Fin n)
    (W : Finset (Fin n)) (F : SimpleGraph (Fin n)) (d r : ℕ) :=
  ∃ B c a v w X Y, ∃ P : Law (Fin k → Fin n),
    Carve H B I c a ∧ Spread P B v w r ∧
    (∀ f, 0 < P.p f → Placed H B (fun x => F.neighborFinset x) W f ∧
      physical H B f ≤ F ∧ ∀ i ∈ I, f (a i) = A i) ∧
    ∀ x y, StarEdge.mass P.p (fun f => (physical H B f).Adj x y) ≤
      2*((k-1:ℕ):ℝ)*(1/(r:ℝ))^2 + 2*d*cost r X Y x + 2*d*cost r X Y y
end
end StarLink
namespace StarSupply
open Finset StarFactor
open scoped Classical
noncomputable section
variable {n L : ℕ} (J : Rows (Fin n))
    (I : Finset ℕ) (D f : ℕ → Finset (Fin n))
theorem lightBuild (sy : Sym J) (ir : ∀ x, x ∉ J x) (hd : ∀ x, 8*n ≤ 9*(J x).card)
    (lp : 3 ≤ L) (big : 768*L ≤ n)
    (count : I.card ≤ n) (three : ∀ i ∈ I, (D i).card ≤ 3)
    (hits : ∀ x, (I.filter fun i => x ∈ D i).card ≤ 4)
    (N : ℕ → Finset ℕ) (sym : ∀ i j, j ∈ N i → i ∈ N j)
    (few : ∀ i, (N i).card ≤ 1)
    (U : ℕ → Finset (Fin n)) (avoid : ∀ i ∈ I, (U i).card ≤ 6) :
    ∃ (R : Rows (Fin n)) (Z : ℕ → Finset (Fin n)),
      (∀ x, (I.filter fun i => x ∈ Z i).card ≤ 96*L) ∧
      Sym R ∧ (∀ x, R x ⊆ J x ∧ (R x).card ≤ 318*L) ∧
      (∀ i ∈ I, Disjoint (D i) (Z i) ∧ Disjoint (Z i) (U i) ∧ (Z i).card ≤ 6*L ∧
       2*L ≤ ((Z i).filter fun x => ∀ y ∈ D i, y ∈ R x).card ∧
       ∀ x ∈ Z i, 2*L ≤ (Z i ∩ R x).card) ∧
      ∀ i ∈ I, ∀ j ∈ I, j ∈ N i → i ≠ j → Disjoint (Z i) (Z j) := by
  obtain ⟨P,d,dis,cnt⟩ := palettes J sy ir hd lp univ
  rw [card_univ,Fintype.card_fin] at cnt
  obtain ⟨a,ok,ne,load⟩ := allocate I (fun i => options J P L (D i) (U i)) N (96*L)
    (by omega) sym few (fun i hi => (Nat.add_le_add_right count _).trans_lt
      (plentiful J sy hd P (fun A h => (d A h).2) dis cnt _ _ (three i hi) (avoid i hi) big lp))
  have mem (i) (hi : i ∈ I) := (mem_filter.mp (ok i hi)).1
  have dense (i) (hi : i ∈ I) := (d _ (mem i hi)).2
  have same (i) (hi : i ∈ I) (j) (hj : j ∈ I) (x) (u : x ∈ a i) (v : x ∈ a j) : a i = a j :=
    Classical.byContradiction fun h => disjoint_left.mp (dis _ (mem i hi) _ (mem j hj) h) u v
  let R := fun x => J x ∩ span I D a x
  let Z := fun i => a i \ D i
  have freq (x) : (I.filter fun i => x ∈ Z i).card ≤ 96*L := by
    let Y := I.filter fun i => x ∈ Z i
    by_cases h : Y.Nonempty
    · obtain ⟨i,hi⟩ := h
      refine le_trans (card_le_card ?_) (load (a i))
      intro j hj
      exact mem_filter.mpr ⟨(mem_filter.mp hj).1,same j (mem_filter.mp hj).1 i
        (mem_filter.mp hi).1 x (mem_sdiff.mp (mem_filter.mp hj).2).1
          (mem_sdiff.mp (mem_filter.mp hi).2).1⟩
    change Y.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp h]
  refine ⟨R,Z,freq,fun x y => by simp only [R,mem_inter,sy x y,spanSym I D a x y],
    fun x => ⟨inter_subset_left,(card_le_card inter_subset_right).trans
      (spanCost I D a three hits (fun i hi => (dense i hi).1) same load x)⟩,?_,?_⟩
  · intro i hi
    obtain ⟨_,c,b⟩ := mem_filter.mp (ok i hi)
    obtain ⟨e,s,t,g⟩ := reserve J sy lp (a i) (D i) (dense i hi) (three i hi) c ir
    have edge (x) (hx : x ∈ Z i) (y) (hy : y ∈ a i ∪ D i) (h : y ∈ J x) : y ∈ R x :=
      mem_inter.mpr ⟨h,mem_union_right _ (mem_biUnion.mpr
        ⟨i,mem_filter.mpr ⟨hi,(mem_sdiff.mp hx).1⟩,hy⟩)⟩
    refine ⟨e,b.mono_left sdiff_subset,s,t.trans (card_le_card ?_),?_⟩
    · intro x hx
      obtain ⟨h,q⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨h,fun y hy => edge _ h _ (mem_union_right _ hy) ((sy x y).mpr (q y hy))⟩
    intro x hx
    apply (g x hx).trans
    apply card_le_card
    intro y hy
    obtain ⟨h,q⟩ := mem_inter.mp hy
    exact mem_inter.mpr ⟨h,edge _ hx _ (mem_union_left _ (mem_sdiff.mp h).1) q⟩
  exact fun i hi j hj k h => (dis _ (mem i hi) _ (mem j hj) (ne i hi j hj k h)).mono
    sdiff_subset sdiff_subset
end
end StarSupply
namespace StarSupply
open Finset StarFactor SimpleGraph
open scoped Classical
noncomputable section
variable {n L : ℕ} {S : Finset ℕ}
theorem lightOwned (G : SimpleGraph (Fin n)) (hd : ∀ x, 8*n ≤ 9*G.degree x)
    (lp : 3 ≤ L) (big : 768*L ≤ n)
    (A : ℕ → Finset (Fin n)) (three : ∀ i < n-1, (A i).card ≤ 3)
    (hits : ∀ x, ((range (n-1)).filter fun i => x ∈ A i).card ≤ 4)
    (o : ℕ → S) (two : ∀ x, ((range (n-1)).filter fun i => o i = x).card ≤ 2) :
    ∃ (D : SimpleGraph (Fin n)) (Z : ℕ → Finset (Fin n)),
      (∀ x, ((range (n-1)).filter fun i => x ∈ Z i).card ≤ 96*L) ∧
      D ≤ G ∧ (∀ x, D.degree x ≤ 318*L) ∧
      (∀ i < n-1, Disjoint (A i) (Z i) ∧ (Z i).card ≤ 6*L ∧
       2*L ≤ ((Z i).filter fun x => ∀ y ∈ A i, D.Adj x y).card ∧
       ∀ x ∈ Z i, 2*L ≤ ((Z i).filter (D.Adj x)).card) ∧
      ∀ i < n-1, ∀ j < n-1, i ≠ j → o i = o j →
        Disjoint (Z i) (Z j) ∧ Disjoint (Z i) (A j) := by
  let I := range (n-1)
  let F := fun i => I.filter (fun j => o j = o i)
  let N := fun i => if i ∈ I then (F i).erase i else ∅
  let U := fun i => (F i).biUnion A
  have sym (i j) (h : j ∈ N i) : i ∈ N j := by
    unfold N at h ⊢
    split at h
    · rename_i hi
      obtain ⟨ne,h⟩ := mem_erase.mp h
      obtain ⟨hj,e⟩ := mem_filter.mp h
      rw [if_pos hj]
      exact mem_erase.mpr ⟨ne.symm,mem_filter.mpr ⟨hi,e.symm⟩⟩
    simp at h
  have few (i) : (N i).card ≤ 1 := by
    unfold N
    split
    · rename_i hi
      have e := card_erase_add_one (show i ∈ F i from mem_filter.mpr ⟨hi,rfl⟩)
      have z : (F i).card ≤ 2 := two (o i)
      omega
    simp
  have small (i) : (U i).card ≤ 6 := by
    refine card_biUnion_le.trans ((sum_le_sum fun j hj =>
      three j (mem_range.mp (mem_filter.mp hj).1)).trans ?_)
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (two (o i))
  have symG : Sym (fun x => G.neighborFinset x) := fun x y => by simp only [mem_neighborFinset,SimpleGraph.adj_comm (u := x) (v := y)]
  obtain ⟨R,Z,freq,s,r,w,c⟩ := lightBuild (fun x => G.neighborFinset x) I A symG (by simp)
    (by simpa using hd) lp big (by simp [I]) (fun i h => three i (mem_range.mp h))
    hits N sym few U (fun i _ => small i)
  obtain ⟨D,e⟩ : ∃ D : SimpleGraph (Fin n), ∀ x y, D.Adj x y ↔ y ∈ R x :=
    ⟨⟨fun x y => y ∈ R x,⟨fun x y => (s x y).mp⟩,⟨fun x h =>
      G.loopless.irrefl x ((G.mem_neighborFinset x x).mp ((r x).1 h))⟩⟩,fun _ _ => Iff.rfl⟩
  refine ⟨D,Z,freq,fun x y h => (G.mem_neighborFinset x y).mp ((r x).1 ((e x y).mp h)),?_,?_,?_⟩
  · intro x
    have a : D.neighborFinset x = R x := by ext;simp only [mem_neighborFinset,e]
    rw [← card_neighborFinset_eq_degree,a]
    exact (r x).2
  · intro i hi
    obtain ⟨a,_,b,m,z⟩ := w i (mem_range.mpr hi)
    refine ⟨a,b,m.trans (card_le_card ?_),?_⟩
    · intro x h
      simp only [mem_filter,e] at h ⊢
      exact h
    intro x hx
    exact (z x hx).trans (card_le_card (fun y h =>
      mem_filter.mpr ⟨(mem_inter.mp h).1,(e x y).mpr (mem_inter.mp h).2⟩))
  intro i hi j hj ne eq
  have u : i ∈ I := mem_range.mpr hi
  have v : j ∈ I := mem_range.mpr hj
  have f : j ∈ F i := mem_filter.mpr ⟨v,eq.symm⟩
  have h : j ∈ N i := by unfold N;rw [if_pos u];exact mem_erase.mpr ⟨ne.symm,f⟩
  exact ⟨c i u j v h ne,(w i u).2.1.mono_right (subset_biUnion_of_mem A f)⟩
end
end StarSupply
namespace StarSupply
open Finset StarEarly SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ}
theorem lightSeparated (G : SimpleGraph (Fin n)) (η p : ℝ)
    (ep : 0 < η) (eu : η ≤ 1/1000) (pu : p ≤ 1/10)
    (reg : ∀ x, |(G.degree x : ℝ) - (1-p+3/2*η)*n| ≤ η^2*n)
    (S : Finset ℕ) (sub : S ⊆ Icc 2 n) (many : 7*n/8 ≤ S.card)
    (m L q : ℕ) (hm : m ≤ n/8) (lp : 600 ≤ L) (big : 768*q*L ≤ n) (qp : 1 ≤ q)
    (u : ℕ → Fin n) (inj : ∀ i < n, ∀ j < n, u i = u j → i = j) :
    ∃ (a : ℕ → Fin n) (o : ℕ → S) (D : SimpleGraph (Fin n)) (Z : ℕ → Finset (Fin n)),
    let A := fun i => ({u i,u (i+1),a i} : Finset (Fin n))
    let B := fun i => insert (u i) (insert (u (i+1)) (Z i))
    (∀ x, ((range (n-1)).filter fun i => x ∈ Z i).card ≤ 96*L) ∧
    (∀ x, ((range (n-1)).filter fun i => a i = x).card ≤ 1) ∧
    D ≤ G ∧ (∀ v, q*D.degree v ≤ n) ∧
    (∀ v, 40*((range (n-1)).filter fun i => v ∈ A i).card ≤ L) ∧
    (∀ i < n-1, (A i).card = 3 ∧ Disjoint (A i) (Z i) ∧
      2*L ≤ ((Z i).filter fun x => ∀ y ∈ A i, D.Adj x y).card ∧
      (∀ x ∈ Z i, 2*L ≤ ((Z i).filter (D.Adj x)).card) ∧ (B i).card ≤ 6*L+2) ∧
    (∀ i j, i < j → j < n-1 → o i = o j → Disjoint (insert (a i) (B i)) (insert (a j) (B j))) ∧
    (∀ i, n/32 ≤ (o i).val ∧ (o i).val ≤ 2*n/3 ∧ (o i).val ∉ front S n m) ∧
    ∀ x, ((range (n-1)).filter fun i => o i = x).card ≤ 2 := by
  have hlarge : 768*L ≤ n := le_trans (by nlinarith) big
  have hn : 64 ≤ n := by omega
  have hd (x) : 8*n ≤ 9*G.degree x := by
    have y := (abs_le.mp (reg x)).1
    have h : 8/9 ≤ 1-p+3/2*η-η^2 := by nlinarith
    have c : 8*(n:ℝ) ≤ 9*G.degree x := by
      linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n)]
    exact_mod_cast c
  obtain ⟨o,h,g,two⟩ := shortOwners S sub many hn m hm
  let r := fun i => if i+2 < n then i+2 else 0
  let a := fun i => u (r i)
  let A := fun i => ({u i,u (i+1),a i} : Finset (Fin n))
  have rlt (i) : r i < n := by unfold r;split <;> omega
  have size (i) (hi : i < n-1) : (A i).card = 3 := by
    have ab : u i ≠ u (i+1) := fun e => by
      have := inj i (by omega) (i+1) (by omega) e
      omega
    have ac : u i ≠ a i := fun e => by
      have z := inj i (by omega) _ (rlt i) e
      unfold r at z;split at z <;> omega
    have bc : u (i+1) ≠ a i := fun e => by
      have z := inj (i+1) (by omega) _ (rlt i) e
      unfold r at z;split at z <;> omega
    simp [A,ab,ac,bc]
  have one (v) : ((range (n-1)).filter fun i => a i = v).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      simp only [mem_filter,mem_range] at hi hj
      have z := inj _ (rlt i) _ (rlt j) (hi.2.trans hj.2.symm)
      unfold r at z
      split_ifs at z <;> omega
  have load (v) : ((range (n-1)).filter fun i => v ∈ A i).card ≤ 4 := by
    refine (endpointCount u a inj v).trans ?_
    have z := one v
    omega
  obtain ⟨D,Z,freq,d,b,w,sep⟩ := lightOwned G hd (by omega : 3 ≤ L) hlarge A
    (fun i hi => (size i hi).le) load o two
  refine ⟨a,o,D,Z,freq,one,d,fun v => ?_,fun v => ?_,?_,?_,h,two⟩
  · exact (Nat.mul_le_mul_left q (b v)).trans (le_trans (by nlinarith) big)
  · have z := load v
    change 40*((range (n-1)).filter fun i => v ∈ A i).card ≤ L
    omega
  · intro i hi
    obtain ⟨z,c,u',q'⟩ := w i hi
    refine ⟨size i hi,z,u',q',?_⟩
    exact (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ c)))
  intro i j hij hj same
  have hi : i < n-1 := by omega
  have diff := g i j hij hj same
  obtain ⟨zz,za⟩ := sep i hi j hj hij.ne same
  have az := (sep j hj i hi hij.ne.symm same.symm).2.symm
  have far : Disjoint (A i) (A j) := by
    refine disjoint_left.mpr ?_
    intro x l r'
    simp only [A,a,mem_insert,mem_singleton] at l r'
    rcases l with e|e|e <;> rcases r' with f|f|f <;>
      have eq := e.symm.trans f <;>
      have t := (show ∀ x y, u x = u y → x < n → y < n → x = y from fun x y z a b => inj x a y b z) _ _ eq (by first | apply rlt | omega) (by first | apply rlt | omega) <;>
      (try unfold r at t) <;> (try split_ifs at t) <;> omega
  have eq (i) : insert (a i) (insert (u i) (insert (u (i+1)) (Z i))) = A i ∪ Z i := by
    ext x
    simp [A];tauto
  rw [eq,eq]
  exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨far,az⟩,
    disjoint_union_right.mpr ⟨za,zz⟩⟩
end
end StarSupply
namespace StarBridge
open StarLink StarBud SimpleGraph StarEarly Finset
open scoped Classical
noncomputable section
variable {n d q k : ℕ} {η : ℝ} {S : Finset ℕ} {G : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)} {R : Supply d G S}
def masks (R : Supply d G S) (j : S) := (R.I j).biUnion R.mask
structure Light (R : Supply d G S) : Prop where
  palette : ∀ x, ((range (n-1)).filter fun i => x ∈ R.Z i).card ≤ 96*R.L
  pin : ∀ x, ((range (n-1)).filter fun i => R.a i = x).card ≤ 1
theorem Light.mask (h : Light R) (x) :
    ((range (n-1)).filter fun i => x ∈ R.mask i).card ≤ 96*R.L+2 := by
  let E := (range (n-1)).filter fun i => x ∈ R.Z i
  let A (j : ℕ) := (range (n-1)).filter fun i => x = R.u (i+j)
  have small (j) (hj : j ≤ 1) : (A j).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi l hl
    simp only [A,mem_filter,mem_range] at hi hl
    have z := R.inj (i+j) (by omega) (l+j) (by omega) (hi.2.symm.trans hl.2)
    omega
  have sub : ((range (n-1)).filter fun i => x ∈ R.mask i) ⊆ E ∪ (A 0 ∪ A 1) := by
    intro i hi
    simp only [Supply.mask,mem_filter,mem_insert] at hi
    simp only [mem_union,A,E,mem_filter,add_zero]
    tauto
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (h.palette x) ?_))
  exact (card_union_le _ _).trans (Nat.add_le_add (small 0 (by decide)) (small 1 le_rfl))
theorem Light.columns (h : Light R) (x) :
    (univ.filter fun j => x ∈ masks R j).card ≤ 96*R.L+2 := by
  refine le_trans (card_le_card ?_) ((card_image_le (f := R.o)).trans (h.mask x))
  intro j hj
  obtain ⟨i,hi,u⟩ := mem_biUnion.mp (mem_filter.mp hj).2
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨(mem_filter.mp hi).1,u⟩,(mem_filter.mp hi).2⟩
theorem start (G : SimpleGraph (Fin n)) (S : Finset ℕ) (T : ∀ k, SimpleGraph (Fin k))
    (hd : 3 ≤ d) (η p : ℝ) (ep : 0 < η) (eu : η ≤ 1/1000) (pu : p ≤ 1/10)
    (reg : ∀ x, |(G.degree x : ℝ) - (1-p+3/2*η)*n| ≤ η^2*n)
    (sub : S ⊆ Icc 2 n) (many : 7*n/8 ≤ S.card)
    (data : ∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d)
    (q : ℕ) (qp : 20000 ≤ q) (hn : threshold d q ≤ n) (np : 0 < n) :
    ∃ U : Start d q G S T, Light U.R := by
  obtain ⟨lp,lg,lq⟩ := lengths q qp hn
  let u := fun i : ℕ => (⟨i%n,Nat.mod_lt _ np⟩ : Fin n)
  have inj : ∀ i < n, ∀ j < n, u i = u j → i = j := by
    intro i hi j hj h
    simpa [u,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using congrArg Fin.val h
  have onto : ∀ v, ∃ i < n, u i = v :=
    fun v => ⟨v.val,v.isLt,Fin.ext (Nat.mod_eq_of_lt v.isLt)⟩
  have sm : 20000*(n/q) ≤ n := le_trans (Nat.mul_le_mul_right _ qp) (Nat.mul_div_le n q)
  have dm : n/q/d*d ≤ n/q := Nat.div_mul_le_self _ _
  have m := Nat.div_le_self (n/q) d
  obtain ⟨a,o,D,Z,freq,one,dg,dd,load,room,safe,owners,few⟩ :=
    StarSupply.lightSeparated G η p ep eu pu reg S sub many (n/q/d) _ q (by omega)
      lp (Nat.mul_div_le _ _) (by omega) u inj
  let R : Supply d G S := ⟨u,onto,inj,a,D,dg,_,lg,lq,Z,o,load,by
    intro i hi
    obtain ⟨r,t,l,b,_⟩ := room i hi
    exact ⟨r,t,le_trans (by omega) l,fun x h => le_trans (by omega) (b x h)⟩,by
    intro i j l h eq
    exact (safe i j l h eq).mono (subset_insert _ _) (subset_insert _ _)⟩
  obtain ⟨F,pre,dis,fee,slack⟩ := frontPack G T S sub data hd (max_le_iff.mp hn).1 η p ep eu pu reg
    (fun x => D.neighborFinset x) (by simp [D.adj_comm]) (n/q) (n/q/d)
    (fun x => by rw [card_neighborFinset_eq_degree,Nat.le_div_iff_mul_le (by omega),mul_comm];exact dd x)
    (by omega)
  refine ⟨⟨R,rfl,dd,fun i h => (room i h).2.2.2.2,safe,owners,few,F,?_,dis,fun x => (fee x).trans dm,slack⟩,⟨freq,one⟩⟩
  intro i hi
  obtain ⟨v,b,c⟩ := pre i hi
  exact ⟨v,fun x y e => ⟨b e,fun t => c x y e ((D.mem_neighborFinset _ _).mpr ((D.adj_comm x y).mp t))⟩⟩
end
end StarBridge
namespace StarBridge
open StarLink StarBud SimpleGraph StarEarly Finset
open scoped Classical
noncomputable section
variable {n d q k : ℕ} {η : ℝ} {S : Finset ℕ} {G : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)} {R : Supply d G S}
theorem whole (H : SimpleGraph (Fin k)) (f : Fin k ↪ Fin n) :
    physical H univ f = H.map f := by
  ext x y
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨_,i,_,j,_,a,u,v⟩
    exact ⟨i,j,a,u,v⟩
  rintro ⟨i,j,e,rfl,rfl⟩
  exact ⟨fun h => e.ne (f.injective h),i,mem_univ _,j,mem_univ _,e,rfl,rfl⟩
structure Shape (R : Supply d G S) (T : ∀ k, SimpleGraph (Fin k)) (j : S) where
  B : Finset (Fin j)
  c : ℕ → Fin j
  a : ℕ → Fin j
  cut : Carve (T j) B (R.I j) c a
variable {j : S}
def Shape.C (z : Shape R T j) (f : Fin j → Fin n) := physical (T j) z.B f
def Shape.Fits (z : Shape R T j) (f : Fin j → Fin n) :=
  Set.InjOn f ↑z.B ∧ (∀ i ∈ R.I j, f (z.a i) = R.a i) ∧ ∀ v ∈ z.B, f v ∉ masks R j
theorem assembleCores (Z : ∀ j, Shape R T j) (f : ∀ j : S, Fin j → Fin n)
    (v : ∀ j, (Z j).Fits (f j)) :
    ∃ P : Cores R T, ∀ j, P.C j = (Z j).C (f j) := by
  refine ⟨⟨fun j => (Z j).B,fun j => (Z j).c,fun j => (Z j).a,f,
    fun j => (Z j).cut,fun j => (v j).1,fun j => (v j).2.1,?_⟩,fun _ => rfl⟩
  intro j i hi x hx hy
  exact (v j).2.2 x hx (mem_biUnion.mpr ⟨i,hi,hy⟩)
def plain (T : ∀ k, SimpleGraph (Fin k)) (j : S) (h : R.I j = ∅) (u : 0 < j.val) :
    Shape R T j where
  B := univ
  c := fun _ => ⟨0,u⟩
  a := fun _ => ⟨0,u⟩
  cut := by constructor <;> simp [h]
theorem untouched (U : Start d q G S T) (j : S) (hj : j.val ∈ front S n (n/q/d)) :
    U.R.I j = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
  have e := (mem_filter.mp hi).2
  exact (U.owners i).2.2 (e.symm ▸ hj)
theorem fixed (U : Start d q G S T) (j : S) (hj : j.val ∈ front S n (n/q/d))
    (z : Shape U.R T j) :
    ∃ f, z.Fits f ∧ z.C f = U.F j := by
  have eq := untouched U j hj
  have full : z.B = univ := by ext; simp [z.cut.core,eq]
  obtain ⟨f,b⟩ := (U.pre _ hj).1
  refine ⟨f,⟨f.injective.injOn,?_,?_⟩,?_⟩
  · simp [eq]
  · simp [masks,eq]
  rw [b,Shape.C,full,whole]
end
end StarBridge
namespace StarCredit
open Finset StarWalk StarLocal StarFair StarClock StarState StarHost StarKernel StarEdge
open scoped Classical
noncomputable section
variable {H I V : Type} {k L : ℕ} {d : ℝ} {W : Finset H}
variable [Fintype V] {w : Window V}
def slot (q : Law (Tape L V)) (i : Fin L) (y : V) := mass q.p (fun a => a i = y)
theorem deviation (b : Plan w) (o : Window.Order L) (v : V) (ρ : Law V) (B : ℝ)
    (cap : ∀ x, ρ.p x ≤ b.r) (small : pairs L*b.r < 1)
    (near : ∀ x, |ρ.p x - (U w).p x| ≤ B*(U w).p x) (y : V) :
    ∑ i, |slot (b.sample o v ρ cap small) i y - 1/size V| ≤ b.bill o B := by
  let p := b.raw o v ρ
  let c := b.r*(pairs L*b.r)/(1-pairs L*b.r)
  have point (i : Fin L) :
      |slot (b.sample o v ρ cap small) i y - 1/size V| ≤ c + b.atom o B i := by
    have h := one_after_rejection p.pos p.total b.rp.le (b.limit o v ρ cap) small i i.isLt y
    have r : slot (b.sample o v ρ cap small) i y =
        accepted p.p (clash (read v) L) (fun z => read v i z = y) := by
      unfold slot Plan.sample
      rw [accepted_law]
      have e : (fun a : Tape L V => a i = y) = (fun a => read v i a = y) := by
        funext a;simp [StarWalk.read,i.isLt]
      rw [e]
    rw [r]
    exact (abs_sub_le _ (mass p.p (fun z => read v i z = y)) _).trans
      (add_le_add h (b.decay o v ρ B near i i.isLt y))
  refine (sum_le_sum (fun i _ => point i)).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold Plan.bill
  have eq : ∑ i : Fin L, b.atom o B i = ∑ i ∈ range L, b.atom o B i := by
    apply sum_bij (fun i _ => i.val)
    · exact fun i _ => mem_range.mpr i.isLt
    · exact fun _ _ _ _ e => Fin.ext e
    · exact fun i hi => ⟨⟨i,mem_range.mp hi⟩,mem_univ _,rfl⟩
    exact fun _ _ => rfl
  rw [eq]
theorem expected (q : Law (Tape L V)) (y : V) (t : Fin L → ℝ) (a a' : ℝ)
    (X : Tape L V → ℝ) (h : ∀ z, 0 < q.p z →
      X z = (∑ i, if z i = y then t i-a' else 0) + (a'-a))
    (bal : a * size V = (∑ i, t i) + a'*(size V-L)) (pos : 0 < size V) :
    mean q X = ∑ i, (slot q i y-1/size V)*(t i-a') := by
  have eq : mean q X = (∑ i, slot q i y*(t i-a')) + (a'-a) := by
    conv_rhs => rhs;rw [← mean_const q (a'-a)]
    unfold mean slot mass
    simp only [sum_mul,ite_mul,zero_mul]
    rw [sum_comm (s := (univ : Finset (Fin L))),← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rcases (q.pos z).eq_or_lt with e|e
    · simp [← e]
    rw [h z e,mul_add,mul_sum]
    simp only [mul_ite,mul_zero]
  simp only [eq,sub_mul,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  linarith
theorem weightedError (q : Law (Tape L V)) (y : V) (t : Fin L → ℝ) (a' E : ℝ)
    (a₀ : 0 ≤ a') (a₁ : a' ≤ d) (b : ∀ i, 0 ≤ t i ∧ t i ≤ d)
    (e : ∑ i, |slot q i y-1/size V| ≤ E) :
    |∑ i, (slot q i y-1/size V)*(t i-a')| ≤ d*E := by
  rw [mul_comm]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right e (a₀.trans a₁)))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  obtain ⟨l,u⟩ := b i
  rw [abs_le];constructor <;> linarith
end
end StarCredit
namespace StarCredit
open Finset StarWalk StarLocal StarFair StarClock StarState StarHost StarKernel StarEdge
open scoped Classical
noncomputable section
variable {H I V : Type} {k L : ℕ} {d : ℝ} {W : Finset H}
variable (p : Book H k) (t : Fin k → ℝ) (x : H)
def credit (j : ℕ) := (∑ i ∈ p.past p.len \ p.past j, t i) / p.left j
theorem nested {i j : ℕ} (h : i ≤ j) (l : j ≤ p.len) :
    p.past i ⊆ p.past j := by
  induction j, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ m _ ih =>
    rw [p.next m l]
    exact (ih (by omega)).trans subset_union_left
theorem positive {j} (h : j ≤ p.len) : 0 < p.left j := by
  have l := (p.monotone j _ h le_rfl).trans_lt p.room
  exact sub_pos.mpr (by exact_mod_cast l)
theorem remaining {j} (h : j ≤ p.len) :
    credit p t j * p.left j = (∑ i ∈ p.past p.len, t i) - ∑ i ∈ p.past j, t i := by
  rw [credit,div_mul_cancel₀ _ (positive p h).ne',sum_sdiff_eq_sub (nested p h le_rfl)]
theorem bounded (hd : 0 ≤ d) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ d)
    {j} (h : j ≤ p.len) :
    0 ≤ credit p t j ∧ credit p t j ≤ d := by
  have l := positive p h
  unfold credit
  refine ⟨div_nonneg (sum_nonneg fun i _ => (ht i).1) l.le,(div_le_iff₀ l).mpr ?_⟩
  calc
    _ ≤ ∑ _i ∈ p.past p.len \ p.past j, d := sum_le_sum fun i _ => (ht i).2
    _ = d*((p.past p.len).card - ((p.past j).card:ℝ)) := by
      rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset (nested p h le_rfl),
        Nat.cast_sub (p.monotone _ _ h le_rfl),mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sub_le_sub (by exact_mod_cast p.room.le) le_rfl) hd
theorem balance {j} (h : j < p.len) :
    credit p t j * p.left j = (∑ i : Fin (p.L j), t (p.b j i)) +
      credit p t (j+1)*(p.left j-p.L j) := by
  have next : p.left j-p.L j = p.left (j+1) := by
    simp only [Book.left,p.add j h,Nat.cast_add];ring
  rw [next,remaining p t h.le,remaining p t h,p.next j h,sum_union (p.fresh j h),
      sum_image (p.b j).injective.injOn]
  ring
def earned (B : Finset (Fin k)) (f : Fin k → H) (w : Fin k → ℝ) (v : H) :=
  ∑ i ∈ B, if f i = v then w i else 0
def phi (s : State k H) := earned (p.past s.1.val) s.2.2 t x +
  if x ∈ pool s then credit p t s.1.val else 0
theorem initial : phi p t x p.start =
    if x ∈ pool p.start then (∑ i ∈ p.past p.len, t i) / (pool p.start).card else 0 := by
  simp [phi,earned,p.zero,credit,p.empty,Book.left]
theorem terminal (s : State k H) (v : p.Valid p.len s) :
    phi p t x s = earned (p.past p.len) s.2.2 t x := by
  simp [phi,v.1,credit]
theorem interval (hd : 0 ≤ d) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ d)
    (s : State k H) (h : s.1.val ≤ p.len) (v : p.Valid s.1.val s) :
    0 ≤ phi p t x s ∧ phi p t x s ≤ d := by
  by_cases hit : ∃ i ∈ p.past s.1.val, s.2.2 i = x
  · obtain ⟨i,hi,rfl⟩ := hit
    rw [phi,if_neg (v.2.2.1 i hi),add_zero,earned,sum_eq_single_of_mem i hi,if_pos rfl]
    · exact ht i
    intro j hj ne
    exact if_neg fun e => ne (v.2.1 hj hi e)
  push Not at hit
  have z : earned (p.past s.1.val) s.2.2 t x = 0 := sum_eq_zero fun i hi => if_neg (hit i hi)
  rw [phi,z,zero_add]
  split
  · exact bounded p t hd ht h
  exact ⟨le_rfl,hd⟩
end
end StarCredit
namespace StarCredit
open Finset StarWalk StarLocal StarFair StarClock StarState StarHost StarKernel StarEdge
open scoped Classical
noncomputable section
variable {H I V : Type} {k L : ℕ} {d : ℝ} {W : Finset H}
variable (p : Book H k) (t : Fin k → ℝ) (x : H)
variable {p} {j : ℕ} {s : State k H}
theorem gain (hj : j < p.len) (_v : p.Valid j s) (z : Tape (p.L j) (pool s)) :
    earned (p.past (j+1)) (place s (p.b j) z) t x =
      earned (p.past j) s.2.2 t x + ∑ i, if (z i).val = x then t (p.b j i) else 0 := by
  rw [earned,p.next j hj,sum_union (p.fresh j hj),sum_image (p.b j).injective.injOn]
  simp only [newLabel]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [oldLabel s _ z i (disjoint_left.mp (p.fresh j hj) hi)]
theorem spent (y : W) (z : Tape L W) (inj : Function.Injective z)
    (f : Fin L → ℝ) (a : ℝ) :
    (∑ i, if (z i).val = y.val then f i else 0) +
      (if y.val ∈ StarHost.erase W z then a else 0) =
      (∑ i, if z i = y then f i-a else 0) + a := by
  rw [erase_eq]
  by_cases hit : ∃ i, z i = y
  · obtain ⟨i,rfl⟩ := hit
    have h : (z i).val ∈ (used z).image Subtype.val :=
      mem_image.mpr ⟨z i,by simp [used],rfl⟩
    rw [if_neg (fun l => (mem_sdiff.mp l).2 h),sum_eq_single i,if_pos rfl,
      sum_eq_single i,if_pos rfl]
    · ring
    · exact fun j _ n => if_neg (fun e => n (inj e))
    · simp
    · exact fun j _ n => if_neg (fun e => n (inj (Subtype.ext e)))
    simp
  push Not at hit
  have yfree : y.val ∈ W \ (used z).image Subtype.val := by
    refine mem_sdiff.mpr ⟨y.property,?_⟩
    intro h
    obtain ⟨u,hu,e⟩ := mem_image.mp h
    simp only [used,mem_image,mem_univ,true_and] at hu
    obtain ⟨i,rfl⟩ := hu
    exact hit i (Subtype.ext e)
  have ne (i) : (z i).val ≠ y.val := fun h => hit i (Subtype.ext h)
  rw [if_pos yfree];simp [ne,hit]
theorem changeAt (hj : j < p.len) (v : p.Valid j s) (r : StarFair.Cell p j s)
    (z : Tape (p.L j) (pool s)) (hz : 0 < (turn hj v r).q.p z) (y : pool s) :
    phi p t y.val ((turn hj v r).next z) - phi p t y.val s =
      (∑ i, if z i = y then t (p.b j i) - credit p t (j+1) else 0) +
        (credit p t (j+1) - credit p t j) := by
  have clk := v.1.trans_lt (hj.trans_le p.fit)
  have inj := (realizes s (p.b j) z clk (p.ord j) p.J r.w r.host
    (p.parent j) r.root r.ok r.bal r.small (p.spare hj v) hz).1
  change phi _ _ _ (grow s clk (p.b j) z) - _ = _
  simp only [phi,grow,v.1]
  change (_ + if y.val ∈ StarHost.erase (pool s) z then _ else _) - _ = _
  rw [gain t y.val hj v,add_assoc,spent y z inj (fun i => t (p.b j i)),if_pos y.property]
  ring
theorem idle (hj : j < p.len) (v : p.Valid j s) (r : StarFair.Cell p j s)
    (z : Tape (p.L j) (pool s)) (out : x ∉ pool s) :
    phi p t x ((turn hj v r).next z) = phi p t x s := by
  have ne (i) : (z i).val ≠ x := fun e => out (e ▸ (z i).property)
  have clk := v.1.trans_lt (hj.trans_le p.fit)
  change phi _ _ _ (grow s clk (p.b j) z) = _
  have no : x ∉ StarHost.erase (pool s) z := by
    rw [erase_eq];exact fun a => out (mem_sdiff.mp a).1
  simp only [phi,grow,v.1]
  rw [gain t x hj v]
  change _ + (if x ∈ StarHost.erase (pool s) z then _ else _) = _
  simp [ne,no,out]
end
end StarCredit
namespace StarCredit
open Finset StarWalk StarLocal StarFair StarClock StarState StarHost StarKernel StarEdge
open scoped Classical
noncomputable section
variable {H I V : Type} {k L : ℕ} {d : ℝ} {W : Finset H}
variable (p : Book H k) (t : Fin k → ℝ) (x : H)
variable {p} {j : ℕ} {s : State k H}
theorem bill_le {S : Type} {W : S → Finset H} {s : S} (m : Move W s) :
    m.bal.bill m.o m.B ≤ m.toll := by
  have p := m.w.pos
  have l := sub_pos.mpr m.spare
  have bp : 0 ≤ m.bal.bill m.o m.B := (sum_nonneg (s := (univ : Finset (Fin m.L)))
      fun _ _ => abs_nonneg _).trans (deviation m.bal m.o m.v m.ρ m.B m.cap m.small m.start m.v)
  rw [Move.toll,le_div_iff₀ l,mul_comm]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) bp
theorem localBound (hj : j < p.len) (v : p.Valid j s) (r : Cell p j s)
    (hd : 0 ≤ d) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ d) :
    let m := turn hj v r
    |mean m.q (fun z => phi p t x (m.next z) - phi p t x s)| ≤ d*m.toll := by
  intro m
  have h := deviation m.bal m.o m.v m.ρ m.B m.cap m.small m.start
  apply le_trans _ (mul_le_mul_of_nonneg_left (bill_le m) hd)
  by_cases e : x ∈ pool s
  · let y : pool s := ⟨x,e⟩
    have z := balance p t hj
    rw [p.amount v] at z
    let g := fun i => t (p.b j i)
    have mp := positive p hj.le
    rw [p.amount v] at mp
    have eq := expected m.q y g (credit p t j) (credit p t (j+1))
      (fun z => phi p t x (m.next z) - phi p t x s) (fun z hz => by
        refine (changeAt t hj v r z hz y).trans (congrArg (· + _) ?_)
        apply sum_congr rfl
        intro i _
        by_cases a : z i = y <;> simp [a,g]) z mp
    refine le_trans (le_of_eq (congrArg abs eq)) ?_
    exact weightedError m.q y g _ _ (bounded p t hd ht hj).1 (bounded p t hd ht hj).2
      (fun i => ht _) (h y)
  have eq (z) : phi p t x (m.next z) - phi p t x s = 0 := sub_eq_zero.mpr (idle t x hj v r z e)
  rw [show (fun z => phi p t x (m.next z) - phi p t x s) = (fun _ => (0:ℝ)) from funext eq,
    mean_const,abs_zero]
  exact mul_nonneg hd ((sum_nonneg fun _ _ => abs_nonneg _).trans (h m.v))
def safe (p : Book H k) (t : Fin k → ℝ) (x : H) (d : ℝ) (s : State k H) :=
  min d (max 0 (phi p t x s))
theorem safe_eq (hd : 0 ≤ d) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ d)
    (h : j ≤ p.len) (v : p.Valid j s) :
    safe p t x d s = phi p t x s := by
  have e := v.1
  subst j
  obtain ⟨a,b⟩ := interval p t x hd ht s h v
  rw [safe,max_eq_right a,min_eq_right b]
theorem mean_sub {V : Type} [Fintype V] (p : Law V) (g h : V → ℝ) :
    mean p (fun z => g z-h z) = mean p g - mean p h := by
  simp only [mean,mul_sub,sum_sub_distrib]
variable {T : I → Finset H} (b : Budget p T) [Fintype H]
open StarStop
theorem stepBound (hd : 0 ≤ d) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ d)
    (gu : b.γ ≤ 1) (hj : j < p.len) (s : State k H) :
    |mean (process pool b.pickF j s) (fun u => safe p t x d (stop b.Y b.radius put j s u)) -
      safe p t x d s| ≤ d*(b.R (j+1) - b.R j) := by
  by_cases h : b.Good j s
  · let a := (b.cert h).choose
    let m := turn h.1 h.2.1 a
    have e : b.pickF j s = some m := dif_pos h
    rw [process,e]
    simp only [Move.step,StarRun.pushmean,stop,if_neg h.2.2,put]
    have eq : mean m.q (fun z => safe p t x d (m.next z)) = mean m.q (fun z => phi p t x (m.next z)) := by
      refine sum_congr rfl fun z _ => ?_
      rcases (m.q.pos z).eq_or_lt with l|l
      · simp [← l]
      exact congrArg (_ * ·) (safe_eq t x hd ht hj ((b.liveF e).2 z l).2)
    have w := localBound t x h.1 h.2.1 a hd ht
    dsimp only at w
    rw [mean_sub,mean_const] at w
    rw [eq,safe_eq t x hd ht hj.le h.2.1]
    exact w.trans (mul_le_mul_of_nonneg_left (b.cert h).choose_spec.2.1 hd)
  simp only [process,Budget.pickF,dif_neg h,mean_pure,stop,put,ite_self,sub_self,abs_zero]
  exact mul_nonneg hd (StarRunE.rise b gu j hj)
end
end StarCredit
namespace StarCredit
open Finset StarWalk StarLocal StarFair StarClock StarState StarHost StarKernel StarEdge
open scoped Classical
noncomputable section
variable {H I V : Type} {k L : ℕ} {d : ℝ} {W : Finset H}
variable (p : Book H k) (t : Fin k → ℝ) (x : H)
variable {p} {T : I → Finset H} (b : Budget p T) [Fintype H] [Fintype I]
open StarStop StarRunF
theorem average {Ω : Type} [Fintype Ω] (p : Law Ω) (f g : Ω → ℝ) {e : ℝ}
    (bd : ∀ z, 0 < p.p z → |f z - g z| ≤ e) :
    |mean p f - mean p g| ≤ e := by
  rw [← mean_sub]
  conv_rhs => rw [← mean_const p e]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro z _
  rcases (p.pos z).eq_or_lt with h|h
  · simp [← h]
  rw [abs_mul,abs_of_pos h]
  exact mul_le_mul_of_nonneg_left (bd z h) h.le
omit [Fintype I] in
theorem telescope (hd : 0 ≤ d) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ d)
    (gu : b.γ ≤ 1) (j) (hj : j ≤ p.len) :
    |mean (law b j) (fun z => safe p t x d z.1) - phi p t x p.start| ≤ d*(b.R j-b.R 0) := by
  rw [project]
  induction j with
  | zero =>
    simp only [stopped,run,mean_pure,safe_eq t x hd ht (Nat.zero_le _) p.initial,
      sub_self,abs_zero,mul_zero,le_refl]
  | succ j ih =>
    specialize ih (by omega)
    unfold stopped
    rw [evolve]
    have eq : d*(b.R (j+1)-b.R j)+d*(b.R j-b.R 0)=d*(b.R (j+1)-b.R 0) := by ring
    refine (abs_sub_le _ _ _).trans (le_trans (add_le_add ?_ ih) eq.le)
    apply average
    exact fun s _ => stepBound t x b hd ht gu hj s
theorem trim {Ω : Type} [Fintype Ω] (p : Law Ω) (F : Ω → Prop)
    (ok : 0 < mass p.p (fun z => ¬F z)) (f : Ω → ℝ) (_hd : 0 ≤ d)
    (bd : ∀ z, 0 ≤ f z ∧ f z ≤ d) :
    |mean (reject p F ok) f - mean p f| ≤ d * mass p.p F := by
  let r := reject p F ok
  have lo : 0 ≤ mean r f := sum_nonneg fun z _ => mul_nonneg (r.pos _) (bd z).1
  have hi : mean r f ≤ d := by
    conv_rhs => rw [← mean_const r d]
    exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (bd z).2 (r.pos _)
  have bal : mass p.p (fun z => ¬F z)*mean r f =
      ∑ z, if ¬F z then p.p z*f z else 0 := by
    unfold mean
    rw [mul_sum]
    apply sum_congr rfl
    intro z _
    change _ * (((if ¬F z then p.p z else 0)/mass p.p (fun z => ¬F z))*f z) = _
    rw [← mul_assoc,mul_div_cancel₀ _ ok.ne',ite_mul,zero_mul]
  have tot : mass p.p (fun z => ¬F z) + mass p.p F = 1 := by
    have one : mass p.p (fun _ => True) = 1 := by simp [mass,p.total]
    simpa only [true_and,one] using split_mass p.p F (fun _ => True)
  have eq : mean r f - mean p f =
      ∑ z, (if F z then p.p z else 0)*(mean r f - f z) := by
    calc
      _ = mass p.p F * mean r f + (∑ z, if ¬F z then p.p z*f z else 0) - mean p f := by
        rw [← bal,← add_mul,add_comm (mass p.p F),tot,one_mul]
      _ = _ := by
        rw [mass,sum_mul,← sum_add_distrib,mean,mean,← sum_sub_distrib]
        apply sum_congr rfl
        intro z _
        by_cases u : F z <;> simp [u]; ring
  rw [show mean (reject p F ok) f - mean p f = _ from eq,mul_comm,mass,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro z _
  by_cases u : F z
  · rw [if_pos u,abs_mul,abs_of_nonneg (p.pos _)]
    apply mul_le_mul_of_nonneg_left _ (p.pos _)
    have a := bd z
    rw [abs_le];constructor <;> linarith
  simp [u]
def target := if x ∈ pool p.start then (∑ i ∈ p.past p.len, t i) / (pool p.start).card else 0
theorem accepted (hd : 0 ≤ d) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ d)
    (gu : b.γ ≤ 1) (hp : 0 < p.len) (sm : loss b < 1) :
    |mean (realLaw b hp sm) (fun z => earned (p.past p.len) z.1.2.2 t x) - target t x (p := p)| ≤
      d*(b.R p.len - b.R 0 + loss b) := by
  let f := fun z : StarFlow.Hist (State k H) H => safe p t x d z.1
  have eq : mean (realLaw b hp sm) (fun z => earned (p.past p.len) z.1.2.2 t x) =
      mean (realLaw b hp sm) f := by
    refine sum_congr rfl fun z _ => ?_
    rcases ((realLaw b hp sm).pos z).eq_or_lt with h|h
    · simp [← h]
    have v := (support b hp sm z h).2
    rw [show f z = _ from safe_eq t x hd ht le_rfl v,terminal p t x _ v]
  rw [eq,show target t x (p := p) = _ from (initial p t x).symm,mul_add,add_comm (d * (b.R p.len-b.R 0))]
  refine (abs_sub_le _ (mean (law b p.len) f) _).trans (add_le_add ?_ (telescope t x b hd ht gu _ le_rfl))
  exact (trim (law b p.len) (fail b) _ f hd (fun z =>
    ⟨le_min hd (le_max_left _ _),min_le_left _ _⟩)).trans (mul_le_mul_of_nonneg_left (failure b hp) hd)
end
end StarCredit
namespace StarBridge
open StarLink StarBud SimpleGraph StarEarly Finset
open scoped Classical
noncomputable section
variable {n d q k : ℕ} {η : ℝ} {S : Finset ℕ} {G : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)} {R : Supply d G S}
open StarCredit
def wt (H : SimpleGraph (Fin k)) (B : Finset (Fin k)) (i : Fin k) : ℝ :=
  (B ∩ H.neighborFinset i).card
def vol (H : SimpleGraph (Fin k)) (B : Finset (Fin k)) := ∑ i ∈ B, wt H B i
theorem wtBound (H : SimpleGraph (Fin k)) (B : Finset (Fin k)) (deg : H.maxDegree ≤ d) (i) :
    0 ≤ wt H B i ∧ wt H B i ≤ d := by
  refine ⟨Nat.cast_nonneg _,Nat.cast_le.mpr ?_⟩
  exact (card_le_card inter_subset_right).trans (by
    rw [card_neighborFinset_eq_degree]
    exact (H.degree_le_maxDegree i).trans deg)
theorem paidAt (H : SimpleGraph (Fin k)) (B : Finset (Fin k))
    (f : Fin k → Fin n) (inj : Set.InjOn f ↑B) (x) :
    earned B f (wt H B) x = ((physical H B f).degree x:ℝ) := by
  rw [← card_neighborFinset_eq_degree]
  unfold earned
  by_cases hit : ∃ i ∈ B, f i = x
  · obtain ⟨i,hi,rfl⟩ := hit
    have eq : (physical H B f).neighborFinset (f i) = (B ∩ H.neighborFinset i).image f := by
      ext y
      rw [mem_neighborFinset]
      constructor
      · rintro ⟨_,u,hu,v,hv,e,l,rfl⟩
        obtain rfl := inj hu hi l
        exact mem_image.mpr ⟨v,mem_inter.mpr ⟨hv,(H.mem_neighborFinset _ _).mpr e⟩,rfl⟩
      intro h
      obtain ⟨v,u,rfl⟩ := mem_image.mp h
      obtain ⟨hv,e⟩ := mem_inter.mp u
      have a := (H.mem_neighborFinset _ _).mp e
      exact ⟨fun eq => a.ne (inj hi hv eq),_,hi,_,hv,a,rfl,rfl⟩
    rw [sum_eq_single_of_mem i hi,if_pos rfl,eq,card_image_of_injOn (inj.mono (by exact
      show (↑(B ∩ H.neighborFinset i) : Set (Fin k)) ⊆ ↑B from fun _ h => (mem_inter.mp h).1))]
    · rfl
    intro j hj ne
    exact if_neg fun h => ne (inj hj hi h)
  push Not at hit
  have eq : (physical H B f).neighborFinset x = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun y h => ?_
    obtain ⟨_,u,hu,_,_,_,e,_⟩ := ((physical H B f).mem_neighborFinset _ _).mp h
    exact hit _ hu e
  rw [eq,card_empty,Nat.cast_zero]
  exact sum_eq_zero fun i hi => if_neg (hit i hi)
theorem double (H : SimpleGraph (Fin k)) (B : Finset (Fin k)) (f : Fin k → Fin n)
    (inj : Set.InjOn f ↑B) :
    vol H B = 2*((physical H B f).edgeFinset.card:ℝ) := by
  have eq : ∑ x, earned B f (wt H B) x = vol H B := by
    unfold earned
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_eq_single (f y),if_pos rfl]
    · exact fun x _ h => if_neg h.symm
    simp
  rw [← eq]
  simp only [paidAt H B f inj,← Nat.cast_sum,sum_degrees_eq_twice_card_edges]
  push_cast
  rfl
theorem loadBounds (H : SimpleGraph (Fin k)) (B : Finset (Fin k))
    (deg : H.maxDegree ≤ d) :
    0 ≤ vol H B ∧ vol H B ≤ B.card*(d:ℝ) := by
  refine ⟨sum_nonneg fun i _ => (wtBound H B deg i).1,?_⟩
  simpa [vol] using sum_le_sum (s := B) (fun i _ => (wtBound H B deg i).2)
end
end StarBridge
namespace StarLedger
open StarFlow StarWalk StarState StarStop StarClock StarFair StarRunF StarLocal StarHost StarTree Finset
open scoped Classical
noncomputable section
variable {H I : Type} [Fintype H] {k : ℕ} (p : Book H k)
def tips (j : ℕ) : Finset (Fin k) :=
  if h : j < p.len then insert (p.b j ⟨0,p.active j h⟩) ((p.parent j).toFinset) else ∅
def flags := (range p.len).biUnion (tips p)
omit [Fintype H] in
theorem few : (flags p).card ≤ 2*p.len := by
  refine card_biUnion_le.trans ?_
  rw [mul_comm]
  apply sum_le_card_nsmul _ _ 2 (fun j hj => ?_) |>.trans
  · simp
  rw [tips,dif_pos (mem_range.mp hj)]
  apply (card_insert_le _ _).trans
  cases p.parent j <;> simp
def Covered (z : Hist (State k H) H) :=
  ∀ i l, p.E z.1.1.val i l → (z.1.2.2 l ∈ z.2 (z.1.2.2 i) ∧ z.1.2.2 i ∈ z.2 (z.1.2.2 l)) ∨
    (i ∈ flags p ∧ l ∈ flags p)
theorem logged {S : Type} {W : S → Finset H} {s : S} (t : Turn W s)
    (a : Tape t.m.L (W s)) (ha : 0 < t.m.q.p a) (i l : Fin t.m.L) (hi : 0 < i.val)
    (par : t.m.o.par i = l.val) :
    (a i).val ∈ t.piece.graph a (a l).val ∧ (a l).val ∈ t.piece.graph a (a i).val := by
  have e := (t.m.bal.support t.m.o t.m.v t.m.ρ t.m.cap t.m.small a ha).2.2 i i.isLt hi
  simp only [par,StarWalk.read,dif_pos i.isLt,dif_pos l.isLt] at e
  have w : arc t.m.o t.m.v (a l) (a i) i a := by
    simp only [arc,par,StarWalk.read,dif_pos i.isLt,dif_pos l.isLt,and_self]
  have mem : i.val ∈ indices t.m.L := mem_erase.mpr ⟨hi.ne',mem_range.mpr i.isLt⟩
  exact ⟨mem_filter.mpr ⟨mem_univ _,(a l).2,(a i).2,e,i,mem,Or.inl w⟩,
    mem_filter.mpr ⟨mem_univ _,(a i).2,(a l).2,(t.m.w.sym _ _).mp e,i,mem,Or.inr w⟩⟩
end
end StarLedger
namespace StarLedger
open StarFlow StarWalk StarState StarStop StarClock StarFair StarRunF StarLocal StarHost StarTree Finset
open scoped Classical
noncomputable section
variable {H I : Type} [Fintype H] {k : ℕ} (p : Book H k)
theorem propagate {j : ℕ} {z : Hist (State k H) H} (old : Covered p z) (hj : j < p.len)
    (v : p.Valid j z.1) (c : Cell p j z.1) (a : Tape (p.L j) (pool z.1))
    (ha : 0 < (turn hj v c).q.p a) :
    let t : Turn pool z.1 := ⟨turn hj v c,p.active _ hj,c.dp⟩
    Covered p (joinDraw z (t.m.next a,t.piece.graph a)) := by
  intro t x y he
  change p.E (t.m.next a).1.val x y at he
  rw [(StarFair.preserve hj v c a ha).1] at he
  let g := fun x => z.2 x ∪ t.piece.graph a x
  change (place z.1 (p.b j) a y ∈ g (place z.1 (p.b j) a x) ∧
    place z.1 (p.b j) a x ∈ g (place z.1 (p.b j) a y)) ∨ _
  rcases p.cover j hj x y he with h|⟨i,l,hi,par,rfl,rfl⟩|⟨i,hi,ext,rfl⟩
  · obtain ⟨xx,yy⟩ := p.ends j hj.le x y h
    rw [oldLabel _ _ _ _ (disjoint_left.mp (p.fresh j hj) xx),
      oldLabel _ _ _ _ (disjoint_left.mp (p.fresh j hj) yy)]
    exact (old x y (by rwa [v.1])).imp (fun h =>
      ⟨mem_union_left _ h.1,mem_union_left _ h.2⟩) id
  · rw [newLabel,newLabel]
    have w := logged t a ha i l hi par
    exact Or.inl ⟨mem_union_right _ w.1,mem_union_right _ w.2⟩
  · have h : i = ⟨0,p.active j hj⟩ := Fin.ext hi
    right
    constructor <;> apply mem_biUnion.mpr <;> refine ⟨j,mem_range.mpr hj,?_⟩ <;>
      simp [tips,hj,ext,h]
variable {p} {T : I → Finset H} (b : Budget p T)
theorem history (j : ℕ) (z : Hist (State k H) H)
    (hz : 0 < (law b j).p z) : Covered p z := by
  induction j generalizing z with
  | zero =>
    simp only [law,StarFlow.Plan.paths,StarWalk.run,pureLaw] at hz
    split at hz
    · rename_i eq
      subst z
      change Covered p (p.start,fun _ => ∅)
      exact fun x y h => (p.init x y (by rwa [p.zero] at h)).elim
    exact (lt_irrefl _ hz).elim
  | succ j ih =>
    obtain ⟨s,c,hs,hc,rfl⟩ := stepWitness (law b j) ((sched b).plan.K j) joinDraw z hz
    have old := ih s hs
    unfold StarFlow.Plan.K at hc
    have ee : (sched b).plan.turn j s.1 = go b j s.1 := rfl
    rw [ee] at hc
    by_cases h : b.Good j s.1
    · let u := (b.cert h).choose
      let t : Turn pool s.1 := ⟨turn h.1 h.2.1 u,p.active j h.1,u.dp⟩
      have eq : go b j s.1 = some t := dif_pos h
      rw [eq] at hc
      obtain ⟨a,ha,rfl⟩ := StarRun.preimage t.m.q (fun a => (t.m.next a,t.piece.graph a)) c hc
      exact propagate p old h.1 h.2.1 u a ha
    have eq : go b j s.1 = none := dif_neg h
    simp only [eq,pureLaw] at hc
    split at hc
    · rename_i e
      subst c
      simpa [joinDraw] using old
    exact (lt_irrefl _ hc).elim
variable [Fintype I]
theorem acceptedTrace (hp : 0 < p.len) (sm : loss b < 1)
    (z) (hz : 0 < (realLaw b hp sm).p z) : Covered p z := by
  apply history b p.len
  have g : ¬fail b z := by
    by_contra h
    simp [realLaw,reject,h] at hz
  simp only [realLaw,reject,if_pos g] at hz
  simpa using (lt_div_iff₀ ((sub_pos.mpr sm).trans_le (survive b hp))).mp hz
end
end StarLedger
namespace StarLedger
open StarFlow StarWalk StarState StarStop StarClock StarFair StarRunF StarLocal StarHost StarTree Finset
open scoped Classical
noncomputable section
variable {H I : Type} [Fintype H] {k : ℕ} (p : Book H k)
open StarCredit
variable {p} {T : I → Finset H} (b : Budget p T) [Fintype I] (hp : 0 < p.len) (sm : loss b < 1)
def tagged (i : Fin k) : ℝ := if i ∈ flags p then 1 else 0
def error := b.R p.len - b.R 0 + loss b
def rate := (2:ℝ)*p.len/(pool p.start).card + error b
theorem flagBound (gu : b.γ ≤ 1) (x : H) :
    mean (realLaw b hp sm) (fun z => earned (p.past p.len) z.1.2.2 (tagged (p := p)) x) ≤
      rate b := by
  have w (i) : 0 ≤ tagged (p := p) i ∧ tagged (p := p) i ≤ 1 := by
    unfold tagged
    split <;> norm_num
  have h := (abs_le.mp (accepted (tagged (p := p)) x b zero_le_one w gu hp sm)).2
  have hh : target (tagged (p := p)) x (p := p) ≤ (2:ℝ)*p.len/(pool p.start).card := by
    unfold target tagged
    split
    · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast (card_le_card (show ((p.past p.len).filter (· ∈ flags p)) ⊆ flags p from
        fun i hi => (mem_filter.mp hi).2)).trans (few p)
    positivity
  unfold rate error
  linarith
def inside (z : Hist (State k H) H) (x : H) (Y : Finset H) : ℝ :=
  ∑ y ∈ Y, if x ≠ y ∧ y ∈ z.2 x then 1 else 0
omit [Fintype I] in
theorem pricePos : 0 ≤ (sched b).plan.price := by
  rw [Schedule.exactPrice]
  exact div_nonneg (mul_nonneg (Real.exp_pos _).le
    (sum_nonneg fun i _ => (sched b).cp i)) (sq_nonneg _)
theorem internal (x : H) (Y : Finset H) :
    mean (realLaw b hp sm) (fun z => inside z x Y) ≤
      (Y.card:ℝ)*((sched b).plan.price/(1-loss b)) := by
  simp only [mean,inside,mul_sum]
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro y _
  by_cases xy : x = y
  · simp only [xy,ne_eq,not_true_eq_false,false_and,if_false,mul_zero,sum_const_zero]
    exact div_nonneg (pricePos b) (sub_nonneg.mpr sm.le)
  simp only [xy,ne_eq,not_false_eq_true,true_and,mul_ite,mul_one,mul_zero]
  refine le_trans ?_ ((StarRunF.edge b hp sm x y xy).trans (div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr sm.le)))
  · apply le_of_eq
    unfold StarEdge.mass
    apply sum_congr rfl
    intro z _
    split_ifs <;> simp_all
  split
  · exact le_rfl
  exact pricePos b
omit [Fintype H] in
theorem hit {B : Finset (Fin k)} {f : Fin k → H} {i : Fin k}
    (a : i ∈ B) (h : i ∈ flags p) (x) (e : f i = x) :
    1 ≤ earned B f (tagged (p := p)) x := by
  have u : ∀ j ∈ B, 0 ≤ (if f j = x then tagged (p := p) j else 0) := by
    intros
    unfold tagged
    split_ifs <;> norm_num
  have v := single_le_sum u a
  rw [if_pos e,tagged,if_pos h] at v
  exact v
end
end StarLedger
namespace StarLedger
open StarFlow StarWalk StarState StarStop StarClock StarFair StarRunF StarLocal StarHost Finset
open StarCredit StarBridge StarBud StarLink SimpleGraph
open scoped Classical
noncomputable section
local instance (priority := 2100) onHist {H : Type} [Fintype H] {k : ℕ} :
    Fintype (Hist (State k H) H) := inferInstance
variable {n k d : ℕ} {I : Type} [Fintype I] {T : I → Finset (Fin n)}
    {p : Book (Fin n) k} (b : Budget p T) (hp : 0 < p.len) (sm : loss b < 1)
    {G : SimpleGraph (Fin k)} {B : Finset (Fin k)}
def row (C : SimpleGraph (Fin n)) (x : Fin n) (Y : Finset (Fin n)) : ℝ :=
  (C.neighborFinset x ∩ Y).card
def Oriented (p : Book (Fin n) k) (G : SimpleGraph (Fin k)) (B : Finset (Fin k)) :=
  p.past p.len = B ∧ ∀ i ∈ B, ∀ j ∈ B, G.Adj i j → p.E p.len i j ∨ p.E p.len j i
omit [Fintype I] in
theorem countInside (z : Hist (State k (Fin n)) (Fin n)) (C : SimpleGraph (Fin n))
    (x : Fin n) (Y : Finset (Fin n)) (e : ∀ y, C.Adj x y → y ∈ z.2 x) :
    row C x Y ≤ inside z x Y := by
  have a : inside z x Y = ∑ y ∈ Y, if x ≠ y ∧ y ∈ z.2 x then (1:ℝ) else 0 := by
    apply sum_congr rfl
    intro y _
    split_ifs <;> rfl
  rw [a,row]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  refine Nat.cast_le.mpr (card_le_card fun y hy => ?_)
  obtain ⟨a,c⟩ := mem_inter.mp hy
  have v := (C.mem_neighborFinset _ _).mp a
  exact mem_filter.mpr ⟨c,v.ne,e _ v⟩
theorem rowBound (deg : G.maxDegree ≤ d) (o : Oriented p G B)
    (z) (hz : 0 < (realLaw b hp sm).p z) (x : Fin n) (Y : Finset (Fin n)) :
    row (physical G B z.1.2.2) x Y ≤ inside z x Y +
      d * earned (p.past p.len) z.1.2.2 (tagged (p := p)) x := by
  have v := (StarRunF.support b hp sm z hz).2
  have inj := v.2.1
  rw [o.1] at inj ⊢
  by_cases h : ∃ i ∈ B, i ∈ flags p ∧ z.1.2.2 i = x
  · obtain ⟨i,a,l,r⟩ := h
    have c : row (physical G B z.1.2.2) x Y ≤ d := by
      refine Nat.cast_le.mpr ((card_le_card inter_subset_left).trans ?_)
      rw [card_neighborFinset_eq_degree]
      exact physicalDegree G B _ inj deg x
    have w : 0 ≤ inside z x Y := sum_nonneg fun _ _ => by split <;> norm_num
    exact c.trans (le_add_of_nonneg_of_le w (le_mul_of_one_le_right (Nat.cast_nonneg _) (hit a l _ r)))
  apply le_add_of_le_of_nonneg _ (mul_nonneg (Nat.cast_nonneg _)
    (sum_nonneg fun _ _ => by unfold tagged; split_ifs <;> norm_num))
  apply countInside
  rintro y ⟨_,i,hi,j,hj,e,rfl,rfl⟩
  have tr := acceptedTrace b hp sm z hz
  unfold Covered at tr
  rw [v.1] at tr
  rcases o.2 i hi j hj e with a|a
  · exact ((tr i j a).resolve_right fun u => h ⟨i,hi,u.1,rfl⟩).1
  exact ((tr j i a).resolve_right fun u => h ⟨i,hi,u.2,rfl⟩).2
theorem rows (gu : b.γ ≤ 1) (deg : G.maxDegree ≤ d) (o : Oriented p G B)
    (x : Fin n) (Y : Finset (Fin n)) :
    mean (realLaw b hp sm) (fun z => row (physical G B z.1.2.2) x Y) ≤
      (Y.card:ℝ)*((sched b).plan.price/(1-loss b)) + d*rate b := by
  refine le_trans ?_ (add_le_add (internal b hp sm x Y)
    (mul_le_mul_of_nonneg_left (flagBound b hp sm gu x) (Nat.cast_nonneg d)))
  rw [mean,mean,mean,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro z _
  rcases ((realLaw b hp sm).pos z).eq_or_lt with e|e
  · simp [← e]
  rw [mul_left_comm (d:ℝ),← mul_add]
  exact mul_le_mul_of_nonneg_left (rowBound b hp sm deg o z e x Y) e.le
theorem degrees (gu : b.γ ≤ 1) (deg : G.maxDegree ≤ d) (o : Oriented p G B)
    (x : Fin n) :
    |mean (realLaw b hp sm) (fun z => ((physical G B z.1.2.2).degree x:ℝ)) -
      (if x ∈ pool p.start then vol G B/(pool p.start).card else 0)| ≤ d*error b := by
  have a := accepted (wt G B) x b (Nat.cast_nonneg _) (wtBound G B deg) gu hp sm
  unfold target at a
  rw [o.1] at a
  refine le_trans (le_of_eq ?_) a
  congr 2
  apply sum_congr rfl
  intro z _
  rcases ((realLaw b hp sm).pos z).eq_or_lt with e|e
  · simp [← e]
  have inj := (StarRunF.support b hp sm z e).2.2.1
  rw [o.1] at inj
  exact congrArg ((realLaw b hp sm).p z * ·) (paidAt G B _ inj x).symm
  unfold StarBridge.vol
  split_ifs <;> rfl
end
end StarLedger
namespace StarLedger
open StarFlow StarWalk StarState StarStop StarClock StarFair StarRunF StarLocal StarHost Finset
open StarCredit StarBridge StarBud StarLink SimpleGraph
open scoped Classical
noncomputable section
open StarSum StarFive StarConvert StarDebit StarRates
variable {n k d : ℕ} {I : Type} [Fintype I] {T : I → Finset (Fin n)}
    {p : Book (Fin n) k} (b : Budget p T) (hp : 0 < p.len) (sm : loss b < 1)
    {G : SimpleGraph (Fin k)} {B : Finset (Fin k)}
variable {β γ α g u D : ℝ} {K R : ℕ}
def tariff (d K : ℕ) (β γ α g u D N M m : ℝ) :=
  Real.exp ((scale β/(M-1))^2 + 4*(1+width d K/(α*N))*(3*g)) *
    (2*m/D + (2*d*scale β*M*(3*g)+2*m*errRate (u+5*g) β γ D)) / M^2
omit [Fintype I] in
theorem totals (p : Book (Fin n) k) : ∑ j ∈ range p.len, count p j ≤ (p.past p.len).card := by
  suffices h : ∀ i ≤ p.len, ∑ j ∈ range i, count p j ≤ (p.past i).card from h _ le_rfl
  intro i
  induction i with
  | zero => simp [p.empty]
  | succ i ih =>
    intro hi
    rw [sum_range_succ,p.add i hi,Nat.cast_add]
    exact add_le_add (ih (Nat.le_of_succ_le hi)) (Nat.cast_le.mpr (Nat.sub_le _ _))
omit [Fintype I] in
theorem charged (d K : ℕ) (reg : Regime β γ α g u D)
    (up : b.R p.len ≤ 5*g) (z : b.R 0 = 2*g) (a : b.γ = γ) (c : b.β = β)
    (v : b.D = D) (w : b.u = u) (m : b.B = 5*g) (l : b.c = width d K/(α*size (Fin n))) :
    priceBound b d ≤ tariff d K β γ α g u D (size (Fin n)) (pool p.start).card
      (p.past p.len).card := by
  have ap := reg.ap
  have bp := reg.bp
  have gp := reg.gp
  obtain ⟨x,_⟩ := card_pos.mp (Nat.zero_lt_of_lt p.room)
  have uv : 0 ≤ u := (abs_nonneg _).trans ((b.degree x).trans_eq w)
  have dp : 0 < D := by linarith [reg.low,reg.gap]
  have h : 0 ≤ u+5*g := by linarith [reg.gap]
  have e : 0 ≤ errRate (u+5*g) β γ D := by unfold errRate; positivity
  have r : b.R p.len - b.R 0 ≤ 3*g := by linarith
  have sc : 0 ≤ scale β := by unfold scale;positivity
  have ww : 0 ≤ width d K := by unfold width;positivity
  unfold priceBound initRisk StarRunF.extra penalty tariff
  have left : p.left 0 = (pool p.start).card := by simp [Book.left,p.empty]
  rw [left,c,l,v,w,m,a]
  simp only [size,Fintype.card_coe]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine le_trans (b := Real.exp _ * (2*((p.past p.len).card:ℝ)/D + (2*d*scale β*(pool p.start).card*(3*g) + 2*(p.past p.len).card*errRate (u+5*g) β γ D))) (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) ?_
  · exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (totals p) (by norm_num)) dp.le)
      (add_le_add (mul_le_mul_of_nonneg_left r (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (totals p) (by norm_num)) e))
  apply mul_le_mul_of_nonneg_right
  · exact Real.exp_le_exp.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_left r (by positivity)))
  have := reg.gap
  positivity
end
end StarLedger
namespace StarLedger
open StarFlow StarWalk StarState StarStop StarClock StarFair StarRunF StarLocal StarHost Finset
open StarCredit StarBridge StarBud StarLink SimpleGraph
open scoped Classical
noncomputable section
open StarSum StarFive StarConvert StarDebit StarRates
variable {n k d : ℕ} {I : Type} [Fintype I] {T : I → Finset (Fin n)}
    {p : Book (Fin n) k} (b : Budget p T) (hp : 0 < p.len) (sm : loss b < 1)
    {G : SimpleGraph (Fin k)} {B : Finset (Fin k)}
variable {β γ α g u D : ℝ} {K R : ℕ}
local instance (priority := 2100) onLabels {H : Type} [Fintype H] {k : ℕ} :
    Fintype (Hist (State k H) H) := onHist
omit [Fintype I] in
theorem orientation {f : ℕ → Fin k} {y : ℕ → ℕ} {q : ℕ} (u : Listing G B B.card f y)
    (full : (range B.card).image f = B) (a : Calendar y d K (range B.card) (q+1))
    (J : Fin n → Finset (Fin n)) (W : Finset (Fin n)) (v : Fin n)
    (fit : B.card ≤ k) (room : B.card < W.card) :
    Oriented (realBook a u.inj J W v fit room) G B := by
  let c := realBook a u.inj J W v fit room
  have edge (i j : ℕ) (ij : i < j) (jl : j < B.card) (h : G.Adj (f i) (f j)) :
      c.E c.len (f i) (f j) := by
    have z := ((u.parent j jl (by omega)).2 i ij).mp h
    exact ⟨j,by change j ∈ a.past (q+1);rw [a.finish];exact mem_range.mpr jl,
      by omega,congrArg f z.symm,rfl⟩
  constructor
  · change (a.past (q+1)).image f = B
    rwa [a.finish]
  intro x hx z hz h
  rw [← full] at hx hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  rcases lt_trichotomy i j with lt|l|lt
  · exact Or.inl (edge i j lt (mem_range.mp hj) h)
  · exact (h.ne (congrArg f l)).elim
  exact Or.inr (edge j i lt (mem_range.mp hi) h.symm)
def labels := StarRun.push (realLaw b hp sm) (fun z => z.1.2.2)
theorem good (o : Oriented p G B) (f) (hf : 0 < (labels b hp sm).p f) :
    Placed G B p.J (pool p.start) f := by
  obtain ⟨z,hz,rfl⟩ := StarRun.preimage _ _ _ hf
  have v := (StarRunF.support b hp sm z hz).2
  have land (i) (hi : i ∈ B) : i ∈ p.past p.len := by rwa [o.1]
  refine ⟨fun i hi j hj => v.2.1 (land i hi) (land j hj),
    fun i hi => v.2.2.2.2.2.1 _ (land i hi),?_⟩
  intro i hi j hj h
  rcases o.2 i hi j hj h with e|e
  · exact v.2.2.2.2.2.2 i j e
  exact (b.sym _ _).mp (v.2.2.2.2.2.2 j i e)
def delta (g N : ℝ) := 3*g + 1/(4*N^2)
def exterior (d K : ℕ) (g N M m : ℝ) :=
  (d:ℝ)*(2*(m/K+1)/M + delta g N)
def resourced (B : Finset (Fin k)) (f : Fin k → Fin n)
    (J : Fin n → Finset (Fin n)) (W : Finset (Fin n)) (t : ℝ) :=
  ∃ U : Finset (Fin n), U ⊆ W ∧ Disjoint U (B.image f) ∧
    ∀ x y, t ≤ ((U ∩ (J x ∩ J y)).card:ℝ)
theorem spare (o : Oriented p G B) (f) (hf : 0 < (labels b hp sm).p f)
    (ref : b.ref = (fun i => frac univ (sets p T i))) (high : b.R p.len ≤ 5*g)
    (code : ∀ x y, 3/2*γ+5*g ≤ frac univ (p.J x ∩ p.J y)) (gp : 0 < γ)
    (room : α*n ≤ ((pool p.start).card:ℝ)-B.card) :
    resourced B f p.J (pool p.start) (3/2*γ*(α*n)) := by
  obtain ⟨z,hz,rfl⟩ := StarRun.preimage _ _ _ hf
  obtain ⟨tr,v⟩ := StarRunF.support b hp sm z hz
  have ok := (b.validF _ le_rfl _ tr).2
  refine ⟨pool z.1,v.2.2.2.2.1,disjoint_left.mpr ?_,?_⟩
  · intro y hy t
    obtain ⟨i,hi,rfl⟩ := mem_image.mp t
    exact v.2.2.1 i (by rwa [o.1]) hy
  intro x y
  let i : Tests (Fin n) I := .inl (.inr (x,y))
  have d : |b.Y i z.1| < b.radius z.1 := lt_of_not_ge (fun h => ok ⟨i,h⟩)
  change |frac (pool z.1) (sets p T i) - b.ref i| < b.R z.1.1.val at d
  have e : sets p T i = p.J x ∩ p.J y := by
    ext l
    simp only [sets,i,Sum.elim_inl,test,mem_inter]
  rw [ref,v.1] at d
  simp only [e] at d
  have val := v.2.2.2.1
  rw [o.1] at val
  have room' : α*n ≤ ((pool z.1).card:ℝ) := by
    have cnt : ((pool z.1).card:ℝ) + B.card = (pool p.start).card := by exact_mod_cast val
    linarith
  have pp : (0:ℝ) < (pool z.1).card := by
    have h := p.room
    rw [o.1] at h
    exact_mod_cast (show 0 < (pool z.1).card by omega)
  have low : 3/2*γ ≤ frac (pool z.1) (p.J x ∩ p.J y) := by
    linarith only [code x y,(abs_lt.mp d).1,high]
  unfold frac at low
  rw [le_div_iff₀ pp] at low
  refine (mul_le_mul_of_nonneg_left room' (by positivity : 0 ≤ 3/2*γ)).trans (low.trans_eq ?_)
  congr 2
  ext i
  simp only [mem_inter]
def mark (D : Finset (Fin k)) (i : Fin k) : ℝ := if i ∈ D then 1 else 0
theorem marked (o : Oriented p G B) (gu : b.γ ≤ 1)
    (D : Finset (Fin k)) (x : Fin n) :
    mean (labels b hp sm) (fun f => earned B f (mark D) x) ≤
      (D.card:ℝ)/(pool p.start).card + error b := by
  have w (i) : 0 ≤ mark D i ∧ mark D i ≤ 1 := by unfold mark;split <;> norm_num
  have h := (abs_le.mp (accepted (mark D) x b zero_le_one w gu hp sm)).2
  have hh : target (mark D) x (p := p) ≤ (D.card:ℝ)/(pool p.start).card := by
    unfold target mark
    split
    · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact Nat.cast_le.mpr (card_le_card fun _ hi => (mem_filter.mp hi).2)
    positivity
  unfold labels error
  rw [StarRun.pushmean,← o.1]
  linarith
theorem ordinaryPlus (tree : G.IsTree) (lk : Linked G B) (ne : B.Nonempty)
    (deg : G.maxDegree ≤ d) (hd : 1 ≤ d) (kp : 2 ≤ K)
    (J : Fin n → Finset (Fin n)) (W : Finset (Fin n)) (T : I → Finset (Fin n))
    (reg : Regime β γ α g u D) (num : Numeric d K R β γ α g 3 n)
    (many : 2880 < exponent g α (width d K)^5*n)
    (sym : ∀ x y, y ∈ J x ↔ x ∈ J y)
    (high : ∀ x, |frac univ (J x)-D| ≤ u)
    (co : ∀ x y, 3/2*γ+5*g ≤ frac univ (J x ∩ J y))
    (exc : (n:ℝ)-W.card ≤ g*n) (space : α*n ≤ (W.card:ℝ)-B.card)
    (lists : Fintype.card I ≤ n^2) :
    ∃ P : Law (Fin k → Fin n), (∀ f, 0 < P.p f → Placed G B J W f) ∧
      (∀ f, 0 < P.p f → resourced B f J W (3/2*γ*(α*n))) ∧
      (∀ D x, mean P (fun f => earned B f (mark D) x) ≤ (D.card:ℝ)/W.card + delta g n) ∧
      (∀ x, |mean P (fun f => ((physical G B f).degree x:ℝ)) -
        (if x ∈ W then StarBridge.vol G B/W.card else 0)| ≤ d*delta g n) ∧
      ∀ x Y, mean P (fun f => row (physical G B f) x Y) ≤
        (Y.card:ℝ)*(tariff d K β γ α g u D n W.card B.card / (1-1/(4*(n:ℝ)^2))) +
          exterior d K g n W.card B.card := by
  obtain ⟨f,y,q,li,full,⟨a⟩,few⟩ := program tree lk ne deg K
  have fit : B.card ≤ k := by simpa using card_le_univ B
  have room : B.card < W.card := by exact_mod_cast (show (B.card:ℝ) < W.card by linarith [num.size])
  obtain ⟨v,_⟩ := card_pos.mp (Nat.zero_lt_of_lt room)
  let c := realBook a li.inj J W v fit room
  have orie : Oriented c G B := orientation li full a J W v fit room
  have eq : size (Fin n) = (n:ℝ) := by simp [size]
  have fs : Fit c d K α := realFit G B li deg a J W v fit room α (by rwa [eq]) few
  obtain ⟨z,ref,r,r0,wg,wb,wd,wu,wh,wc,t⟩ := fine c T fs reg (by rwa [eq] : Numeric d K R β γ α g 3 (size (Fin n)))
    (by rwa [eq]) sym high (by
      intro x y
      refine (co x y).trans (le_of_eq ?_)
      apply congrArg (frac univ)
      ext i
      simp only [mem_inter]
      rfl) (by rw [eq];exact exc) (by simpa using lists)
  rw [eq] at t
  have err : loss z < 1/(4*(n:ℝ)^2) := t
  have nn : (1:ℝ) ≤ n := by
    exact_mod_cast (Nat.zero_lt_of_lt room).trans_le (by simpa using card_le_univ W : W.card ≤ n)
  have sm0 : 1/(4*(n:ℝ)^2) < 1 := by rw [div_lt_one (by positivity)];nlinarith
  have sm := err.trans sm0
  have gu := wg.trans_le reg.gu
  have pr := (StarRunF.actual li deg a J W v fit room z gu hd kp).trans
    (charged z d K reg r r0 wg wb wd wu wh wc)
  rw [eq,orie.1] at pr
  have cost : error z ≤ delta g n := by unfold error delta;linarith
  refine ⟨labels z fs.pos sm,good z fs.pos sm orie,?_,?_,?_,?_⟩
  · exact fun _ hf => spare z fs.pos sm orie _ hf ref r co reg.gp space
  · exact fun D x => (marked z fs.pos sm orie gu D x).trans (add_le_add le_rfl cost)
  · intro x
    unfold labels
    rw [StarRun.pushmean]
    exact (degrees z fs.pos sm gu deg orie x).trans (mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg _))
  intro x Y
  unfold labels
  rw [StarRun.pushmean]
  refine (rows z fs.pos sm gu deg orie x Y).trans (add_le_add
    (mul_le_mul_of_nonneg_left (div_le_div₀ ((pricePos z).trans pr) pr (sub_pos.mpr sm0)
      (sub_le_sub_left err.le 1)) (Nat.cast_nonneg _)) ?_)
  have qle : (c.len:ℝ) ≤ (B.card:ℝ)/K+1 := by
    change ((q+1:ℕ):ℝ) ≤ _
    push_cast
    refine add_le_add_left ?_ _
    rw [le_div_iff₀ (show (0:ℝ) < K by exact_mod_cast (show 0 < K by omega))]
    exact_mod_cast few.le
  exact mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left qle (by norm_num)) (Nat.cast_nonneg _)) cost) (Nat.cast_nonneg _)
end
end StarLedger
namespace StarLedger
open StarFlow StarWalk StarState StarStop StarClock StarFair StarRunF StarLocal StarHost Finset
open StarCredit StarBridge StarBud StarLink SimpleGraph
open scoped Classical
noncomputable section
open StarSum StarFive StarConvert StarDebit StarRates
variable {n k d : ℕ} {I : Type} [Fintype I] {T : I → Finset (Fin n)}
    {p : Book (Fin n) k} (b : Budget p T) (hp : 0 < p.len) (sm : loss b < 1)
    {G : SimpleGraph (Fin k)} {B : Finset (Fin k)}
variable {β γ α g u D : ℝ} {K R : ℕ}
theorem ordinary (tree : G.IsTree) (lk : Linked G B) (ne : B.Nonempty)
    (deg : G.maxDegree ≤ d) (hd : 1 ≤ d) (kp : 2 ≤ K)
    (J : Fin n → Finset (Fin n)) (W : Finset (Fin n)) (T : I → Finset (Fin n))
    (reg : Regime β γ α g u D) (num : Numeric d K R β γ α g 3 n)
    (many : 2880 < exponent g α (width d K)^5*n)
    (sym : ∀ x y, y ∈ J x ↔ x ∈ J y)
    (high : ∀ x, |frac univ (J x)-D| ≤ u)
    (co : ∀ x y, 3/2*γ+5*g ≤ frac univ (J x ∩ J y))
    (exc : (n:ℝ)-W.card ≤ g*n) (space : α*n ≤ (W.card:ℝ)-B.card)
    (lists : Fintype.card I ≤ n^2) :
    ∃ P : Law (Fin k → Fin n), (∀ f, 0 < P.p f → Placed G B J W f) ∧
      (∀ x, |mean P (fun f => ((physical G B f).degree x:ℝ)) -
        (if x ∈ W then StarBridge.vol G B/W.card else 0)| ≤ d*delta g n) ∧
      ∀ x Y, mean P (fun f => row (physical G B f) x Y) ≤
        (Y.card:ℝ)*(tariff d K β γ α g u D n W.card B.card / (1-1/(4*(n:ℝ)^2))) +
          exterior d K g n W.card B.card := by
  obtain ⟨p,ok,_,_,e,a⟩ := ordinaryPlus tree lk ne deg hd kp J W T reg num many sym high co exc space lists
  exact ⟨p,ok,e,a⟩
end
end StarLedger
namespace StarTwig
open StarBud StarFive Finset SimpleGraph
open scoped Classical
noncomputable section
variable {k n d : ℕ} {G : SimpleGraph (Fin k)} {x v : Fin k} (s : Levels G x)
def down (v : Fin k) (t : ℕ) : Finset (Fin k) :=
  match t with
  | 0 => {v}
  | t+1 => insert v (((G.neighborFinset v).filter fun i => s.l v + 1 = s.l i).biUnion
      (fun i => down i t))
theorem root (v : Fin k) (t : ℕ) : v ∈ down s v t := by cases t <;> simp [down]
theorem below (t : ℕ) {v u : Fin k} (a : G.Adj v u) (h : s.l v + 1 = s.l u) :
    down s u t ⊆ down s v (t+1) := by
  rw [down]
  exact fun _ e => mem_insert_of_mem (mem_biUnion.mpr
    ⟨u,mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr a,h⟩,e⟩)
theorem size (deg : G.maxDegree ≤ d) (v : Fin k) (t : ℕ) :
    (down s v t).card ≤ (d+1)^t := by
  induction t generalizing v with
  | zero => simp [down]
  | succ t ih =>
    let A := (G.neighborFinset v).filter fun i => s.l v + 1 = s.l i
    have sm : A.card ≤ d := (card_filter_le _ _).trans (by
      rw [card_neighborFinset_eq_degree];exact (G.degree_le_maxDegree _).trans deg)
    have e := sum_le_sum (s := A) (fun i _ => ih i)
    rw [sum_const,smul_eq_mul] at e
    rw [down,pow_succ]
    refine (card_insert_le _ _).trans (le_trans (b := d*(d+1)^t+1) ?_ ?_)
    · exact Nat.add_le_add_right (card_biUnion_le.trans (e.trans (Nat.mul_le_mul_right _ sm))) 1
    nlinarith [show 0 < (d+1)^t by positivity]
theorem heights (t : ℕ) (u) (hu : u ∈ down s v t) :
    s.l v ≤ s.l u ∧ ∀ {y} (r : Levels G y), r.l u ≤ r.l v + t := by
  induction t generalizing v with
  | zero =>
    simp only [down,mem_singleton] at hu
    simp [hu]
  | succ t ih =>
    rw [down] at hu
    rcases mem_insert.mp hu with rfl|h
    · exact ⟨le_rfl,fun r => Nat.le_add_right _ _⟩
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp h
    obtain ⟨adj,e⟩ := mem_filter.mp hi
    have p := ih h
    refine ⟨by omega,fun r => ?_⟩
    have := p.2 r
    have := r.grad v i ((G.mem_neighborFinset _ _).mp adj)
    omega
theorem border (t : ℕ) (mx : ∀ i, s.l i ≤ s.l v + t)
    {i j : Fin k} (hi : i ∈ down s v t) (hj : j ∉ down s v t) (e : G.Adj i j) :
    i = v ∧ s.l j + 1 = s.l v := by
  induction t generalizing v with
  | zero =>
    simp only [down,mem_singleton] at hi
    subst i
    have := s.grad v j e
    have := mx j
    omega
  | succ t ih =>
    rw [down] at hi
    rcases mem_insert.mp hi with rfl|h
    · exact ⟨rfl,(s.grad i j e).resolve_left (fun z => hj (below s t e z (root s _ _)))⟩
    obtain ⟨l,hl,h⟩ := mem_biUnion.mp h
    obtain ⟨a,b⟩ := mem_filter.mp hl
    have adj := (G.mem_neighborFinset _ _).mp a
    obtain ⟨rfl,z⟩ := ih (fun u => by have := mx u;omega) h (fun u => hj (below s t adj b u))
    obtain ⟨w,_,_,uniq⟩ := s.down i (by omega)
    have eq := (uniq j e z).trans (uniq v adj.symm b).symm
    exact (hj (eq.symm ▸ root s _ _)).elim
end
end StarTwig
namespace StarTwig
open StarBud StarFive Finset SimpleGraph
open scoped Classical
noncomputable section
variable {k n d : ℕ} {G : SimpleGraph (Fin k)} {x v : Fin k} (s : Levels G x)
structure Tip (G : SimpleGraph (Fin k)) (d : ℕ) where
  B : Finset (Fin k)
  c : Fin k
  a : Fin k
  v : Fin k
  r : Fin k
  bud : Bud G c a
  va : G.Adj a v
  vr : G.Adj v r
  small : B.card ≤ (d+1)^3
  vin : v ∈ B
  ain : a ∈ B
  out : r ∉ B
  sub : cut G c a ⊆ B
  stay : a ∉ cut G c a ∧ v ∉ cut G c a
  only : ∀ i ∈ B, ∀ j ∉ B, G.Adj i j → i = v ∧ j = r
  near : ∀ {y} (u : Levels G y), ∀ i ∈ B, u.l i ≤ u.l v + 3
theorem deepEnd (s : Levels G x) (deg : G.maxDegree ≤ d) :
    ∃ t : Tip G d, ∀ i ∈ t.B, 4 ≤ s.l i := by
  obtain ⟨z,hz⟩ := s.tall
  obtain ⟨y,_,hy⟩ := exists_max_image univ s.l ⟨z,mem_univ _⟩
  have hi := hz.trans (hy _ (mem_univ z))
  obtain ⟨c,e,w,_⟩ := s.down y (by omega)
  obtain ⟨a,b,r,h⟩ := s.down c (by omega)
  obtain ⟨v,p,q,_⟩ := s.down a (by omega)
  obtain ⟨l,f,g,o⟩ := s.down v (by omega)
  have bud : Bud G c a := by
    refine ⟨b,⟨y,e.symm,by intro eq;subst a;omega⟩,?_⟩
    intro i ci ia j ij
    have eq := (s.grad c i ci).resolve_right (fun t => ia (h i ci t))
    have m := hy _ (mem_univ j)
    obtain ⟨u,_,_,unique⟩ := s.down i (by omega)
    exact (unique j ij (by have := s.grad i j ij;omega)).trans (unique c ci.symm eq).symm
  have a1 := below s 2 p.symm q
  have a2 := below s 1 b.symm r
  have sub : cut G c a ⊆ down s v 3 := by
    intro i hx
    apply a1;apply a2
    rcases mem_insert.mp hx with rfl|u
    · exact root s _ _
    obtain ⟨ne,adj⟩ := StarBud.mem.mp u
    exact below s 0 adj ((s.grad c i adj).resolve_right
      (fun t => ne (h i adj t))) (root s _ _)
  have outside : l ∉ down s v 3 := fun h => by have := (heights s 3 l h).1;omega
  have stay : v ∉ cut G c a := by
    intro hh
    rcases mem_insert.mp hh with u|u
    · rw [u] at q;omega
    have := s.grad c v (StarBud.mem.mp u).2
    omega
  have mx (i) : s.l i ≤ s.l v+3 := by have := hy i (mem_univ _);omega
  refine ⟨⟨down s v 3,c,a,v,l,bud,p,f,size s deg v 3,root s _ _,a1 (root s _ _),outside,sub,
    ⟨by simp [cut,b.ne.symm,leaves],stay⟩,?_,fun u i hi => (heights s 3 i hi).2 u⟩,?_⟩
  · intro i hi j hj adj
    obtain ⟨e,t⟩ := border s 3 mx hi hj adj
    exact ⟨e,o j (e ▸ adj) t⟩
  intro i u
  have := (heights s 3 i (v := v) u).1
  omega
theorem both (tree : G.IsTree) (deg : G.maxDegree ≤ d) (big : (d+1)^7 < k) :
    ∃ a b : Tip G d, Disjoint a.B b.B ∧ a.r ∉ b.B ∧ b.r ∉ a.B ∧
      ∀ i ∈ a.B, ∀ j ∈ b.B, ¬G.Adj i j := by
  obtain ⟨x⟩ := tree.connected.nonempty
  obtain ⟨u⟩ := levels tree deg big x
  obtain ⟨a,_⟩ := deepEnd u deg
  obtain ⟨s⟩ := levels tree deg big a.v
  obtain ⟨b,high⟩ := deepEnd s deg
  have z := s.start
  have dis : Disjoint a.B b.B := disjoint_left.mpr fun i h t =>
    by have := a.near s i h;have := high i t;omega
  have out : a.r ∉ b.B := fun h => by have := high a.r h;have := s.grad _ _ a.vr;omega
  have no (i) (hi : i ∈ a.B) (j) (hj : j ∈ b.B) (e : G.Adj i j) : False :=
    out ((a.only _ hi j (disjoint_right.mp dis hj) e).2 ▸ hj)
  exact ⟨a,b,dis,out,fun h => no _ h _ b.vin b.vr.symm,no⟩
end
end StarTwig
namespace StarTwig
open StarBud StarFive Finset SimpleGraph
open scoped Classical
noncomputable section
variable {k n d : ℕ} {G : SimpleGraph (Fin k)} {x v : Fin k} (s : Levels G x)
theorem Tip.remove {B : Finset (Fin k)} (b : Tip G d) (link : Linked G B) :
    Linked G (B \ b.B) := by
  intro H sub i hi j hj
  let f := fun y => if y ∈ b.B then b.r else y
  have lift (s) (hs : s ∈ B) (v) (hv : v ∈ B) (e : G.Adj s v) :
      H.Reachable (f s) (f v) := by
    by_cases u : s ∈ b.B
    · by_cases w : v ∈ b.B
      · simp [f,u,w]
      simp [f,u,(b.only _ u _ w e).2]
    by_cases w : v ∈ b.B
    · simp [f,w,(b.only _ w _ u e.symm).2]
    simp only [f,if_neg u,if_neg w]
    exact (sub _ (mem_sdiff.mpr ⟨hs,u⟩) _ (mem_sdiff.mpr ⟨hv,w⟩) e).reachable
  let J : SimpleGraph (Fin k) := SimpleGraph.mk (fun x y => x ≠ y ∧ H.Reachable (f x) (f y))
    (by constructor;intro x y h;exact ⟨h.1.symm,h.2.symm⟩) (by constructor;intro x;exact fun h => h.1 rfl)
  have tr {v w} (p : J.Walk v w) : H.Reachable (f v) (f w) := by
    induction p with
    | nil => exact .rfl
    | cons e _ ih => exact e.2.trans ih
  obtain ⟨p⟩ := link J (fun s hs v hv e => ⟨e.ne,lift s hs v hv e⟩)
    i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1
  simpa [f,(mem_sdiff.mp hi).2,(mem_sdiff.mp hj).2] using tr p
end
end StarTwig
namespace StarTwig
open StarBud StarFive Finset SimpleGraph
open scoped Classical
noncomputable section
variable {k n d : ℕ} {G : SimpleGraph (Fin k)} {x v : Fin k} (s : Levels G x)
structure Patch (G : SimpleGraph (Fin k)) (d : ℕ) (B A : Finset (Fin k))
    (u v r w z h : Fin k) : Prop where
  sub : A ⊆ B
  linked : Linked G A
  full : Linked G B
  first : r ∈ A ∧ G.Adj r v ∧ v ∈ B \ A ∧ G.Adj v u ∧ u ∈ B \ insert v A
  second : h ∈ A ∧ G.Adj h z ∧ z ∈ B \ insert u (insert v A) ∧
    G.Adj z w ∧ w ∈ B \ insert z (insert u (insert v A))
  small : (B \ A).card ≤ 2*(d+1)^3
  boundary : ∀ i ∈ B \ A, ∀ j ∈ A, G.Adj i j → j = r ∨ j = h
def centerBody (a b : Tip G d) := (univ \ a.B) \ b.B
theorem patch (tree : G.IsTree) (a b : Tip G d) (sep : Disjoint a.B b.B)
    (ar : a.r ∉ b.B) (br : b.r ∉ a.B)
    {B : Finset (Fin k)} (lk : Linked G B) (sub : centerBody a b ⊆ B)
    (u : a.a ∈ B) (v : a.v ∈ B) (w : b.a ∈ B) (z : b.v ∈ B) :
    Patch G d B (centerBody a b) a.a a.v a.r b.a b.v b.r := by
  let A := centerBody a b
  have na {i} (hi : i ∈ a.B) : i ∉ A := fun e => (mem_sdiff.mp (mem_sdiff.mp e).1).2 hi
  have nb {i} (hi : i ∈ b.B) : i ∉ A := fun e => (mem_sdiff.mp e).2 hi
  have outside : B \ A ⊆ a.B ∪ b.B := by
    intro i e
    by_contra h
    exact (mem_sdiff.mp e).2 (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun t => h (mem_union_left _ t)⟩,
      fun t => h (mem_union_right _ t)⟩)
  have cross {i j} (hi : i ∈ b.B) (hj : j ∈ a.B) : i ≠ j :=
    fun e => disjoint_left.mp sep hj (e ▸ hi)
  refine ⟨sub,b.remove (a.remove (wholeLink tree)),lk,⟨?_,a.vr.symm,mem_sdiff.mpr ⟨v,na a.vin⟩,
    a.va.symm,mem_sdiff.mpr ⟨u,?_⟩⟩,⟨?_,b.vr.symm,mem_sdiff.mpr ⟨z,?_⟩,b.va.symm,
    mem_sdiff.mpr ⟨w,?_⟩⟩,?_,?_⟩
  · exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,a.out⟩,ar⟩
  · simp [a.va.ne];exact na a.ain
  · exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,br⟩,b.out⟩
  · simp [cross b.vin a.ain,cross b.vin a.vin];exact nb b.vin
  · simp [b.va.ne,cross b.ain a.ain,cross b.ain a.vin];exact nb b.ain
  · rw [two_mul]
    exact (card_le_card outside).trans ((card_union_le _ _).trans (Nat.add_le_add a.small b.small))
  intro i hi j hj e
  rcases mem_union.mp (outside hi) with t|t
  · exact Or.inl (a.only i t j (mem_sdiff.mp (mem_sdiff.mp hj).1).2 e).2
  exact Or.inr (b.only i t j (mem_sdiff.mp hj).2 e).2
end
end StarTwig
namespace StarTwig
open StarBud StarFive Finset SimpleGraph
open scoped Classical
noncomputable section
variable {k n d : ℕ} {G : SimpleGraph (Fin k)} {x v : Fin k} (s : Levels G x)
open StarPins StarWalk StarEdge
variable {a w r h z : Fin k} {A B S : Finset (Fin k)}
    {J : Fin n → Finset (Fin n)} {W U : Finset (Fin n)}
    {X Y : Fin n} {f : Fin k → Fin n} {m : ℕ}
def Held (G : SimpleGraph (Fin k)) (J : Fin n → Finset (Fin n)) (W : Finset (Fin n))
    (A S : Finset (Fin k)) (a w : Fin k) (X Y : Fin n) (f : Fin k → Fin n) (m : ℕ) :=
  ∃ p : Law (Fin k → Fin n), Spread p (S \ A) a w m ∧ ∀ g, 0 < p.p g →
    Placed G S J W g ∧ g a = X ∧ g w = Y ∧ ∀ i ∈ A, g i = f i
structure Buffer (A B : Finset (Fin k)) (f : Fin k → Fin n) (J : Fin n → Finset (Fin n))
    (U W : Finset (Fin n)) (m : ℕ) : Prop where
  pos : 0 < m
  sub : U ⊆ W
  clear : Disjoint U (A.image f)
  rich : ∀ x y, (B \ A).card + m ≤ (U ∩ (J x ∩ J y)).card
theorem addOne (sym : ∀ x y, y ∈ J x ↔ x ∈ J y)
    (buf : Buffer A B f J U W m) (ok : Held G J W A S a w X Y f m)
    (asub : A ⊆ S) (sub : S ⊆ B) (ha : a ∈ S) (hw : w ∈ S) (out : v ∉ S)
    (l i : Fin k) (few : ∀ j ∈ S, G.Adj j v → j = l ∨ j = i) :
    Held G J W A (insert v S) a w X Y f m := by
  obtain ⟨p,sp,live⟩ := ok
  let L := fun g : Fin k → Fin n => U ∩ (J (g l) ∩ J (g i))
  let choices := fun g => L g \ (S \ A).image g
  have room (g) (_ : 0 < p.p g) : m ≤ (choices g).card := by
    have a : (L g).card ≤ (choices g).card + ((S \ A).image g).card := card_le_card_sdiff_add_card
    have e : ((S \ A).image g).card ≤ (B \ A).card :=
      card_image_le.trans (card_le_card (sdiff_subset_sdiff sub Subset.rfl))
    have u : (B \ A).card + m ≤ (L g).card := buf.rich _ _
    omega
  obtain ⟨q,h,supp⟩ := grow (v := v) sp buf.pos choices room X
  have va : v ∉ A := fun u => out (asub u)
  have eq : insert v S \ A = insert v (S \ A) := by
    ext j
    by_cases e : j = v
    · simp [e,va]
    simp [e]
  refine ⟨q,eq.symm ▸ h,?_⟩
  intro t ht
  obtain ⟨g,x,hg,hx,rfl⟩ := supp t ht
  obtain ⟨pg,u,y,old⟩ := live g hg
  obtain ⟨ch,ne⟩ := mem_sdiff.mp hx
  have fr : x ∉ S.image g := by
    intro hit
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hit
    by_cases a : b ∈ A
    · exact disjoint_left.mp buf.clear (mem_inter.mp ch).1 (mem_image.mpr ⟨b,a,(old b a).symm⟩)
    exact ne (mem_image.mpr ⟨b,mem_sdiff.mpr ⟨hb,a⟩,rfl⟩)
  obtain ⟨p',o⟩ := insertAt sym pg v out (L g) (inter_subset_left.trans buf.sub) x ch (by
      let _ : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a = b)
      intro t
      obtain ⟨i,hi,h⟩ := mem_image.mp t
      exact fr (@Finset.mem_image _ _ (instDecidableEqFin n) _ _ _ |>.mpr ⟨i,hi,h⟩))
    (fun j hj e => by
      rcases few j hj e with rfl|rfl
      · exact fun _ t => (mem_inter.mp (mem_inter.mp t).2).1
      exact fun _ t => (mem_inter.mp (mem_inter.mp t).2).2)
  exact ⟨p',(o a ha).trans u,(o w hw).trans y,fun i hi => (o i (asub hi)).trans (old i hi)⟩
theorem finish (tree : G.IsTree) (lk : Linked G B) (sym : ∀ x y, y ∈ J x ↔ x ∈ J y)
    (buf : Buffer A B f J U W m) (ok : Held G J W A S a w X Y f m)
    (asub : A ⊆ S) (sub : S ⊆ B) (ha : a ∈ S) (hw : w ∈ S) (conn : Linked G S) :
    Held G J W A B a w X Y f m := by
  suffices t : ∀ i : ℕ, ∀ S, (B \ S).card ≤ i → Held G J W A S a w X Y f m →
      A ⊆ S → S ⊆ B → a ∈ S → w ∈ S → Linked G S → Held G J W A B a w X Y f m from
    t _ S le_rfl ok asub sub ha hw conn
  intro i
  induction i with
  | zero =>
    intro D le q _ s _ _ _
    have eq := Subset.antisymm s (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega : (B \ D).card = 0)))
    rwa [← eq]
  | succ i ih =>
    intro D le q a0 s u v l
    by_cases eq : D = B
    · rwa [← eq]
    obtain ⟨p,hp,b,hb,e⟩ := StarFive.within lk ⟨a,u⟩ s eq
    obtain ⟨bb,bd⟩ := mem_sdiff.mp hb
    apply ih (insert b D) _ (addOne sym buf q a0 s u v bd p p
      (fun _ hx adj => Or.inl (unique_old tree l hp bd e _ hx adj)))
      (a0.trans (subset_insert _ _)) (insert_subset bb s)
      (mem_insert_of_mem u) (mem_insert_of_mem v) (link_step l hp e)
    have eq : B \ insert b D = (B \ D).erase b := by ext; simp;tauto
    rw [eq,card_erase_of_mem hb]
    omega
end
end StarTwig
namespace StarTwig
open StarBud StarFive Finset SimpleGraph
open scoped Classical
noncomputable section
variable {k n d : ℕ} {G : SimpleGraph (Fin k)} {x v : Fin k} (s : Levels G x)
open StarPins StarWalk StarEdge
variable {a w r h z : Fin k} {A B S : Finset (Fin k)}
    {J : Fin n → Finset (Fin n)} {W U : Finset (Fin n)}
    {X Y : Fin n} {f : Fin k → Fin n} {m : ℕ}
theorem pin {H : Type} {L : H → Finset H} {D : Finset H} (sym : ∀ x y, y ∈ L x ↔ x ∈ L y)
    {g : Fin k → H} (pg : Placed G S L D g) (out : a ∉ S)
    (iso : ∀ i ∈ S, ¬G.Adj i a) (t : H) (ht : t ∈ D) (fr : ∀ i ∈ S, g i ≠ t) :
    Placed G (insert a S) L D (Function.update g a t) ∧
      ∀ y ∈ S, Function.update g a t y = g y :=
  insertAt sym pg _ out D Subset.rfl t ht
    (fun h => by obtain ⟨i,hi,e⟩ := mem_image.mp h;exact fr i hi e)
    (fun i hi h => (iso i hi h).elim)
theorem seed (sym : ∀ x y, y ∈ J x ↔ x ∈ J y)
    (pg : Placed G A J W f) (oa : a ∉ A) (ow : w ∉ insert a A)
    (ia : ∀ i ∈ A, ¬G.Adj i a) (iw : ∀ i ∈ insert a A, ¬G.Adj i w)
    (hx : X ∈ W) (hy : Y ∈ W) (ne : X ≠ Y) (free : ∀ i ∈ A, f i ≠ X ∧ f i ≠ Y) :
    Held G J W A (insert w (insert a A)) a w X Y f m := by
  obtain ⟨p,u⟩ := pin sym pg oa ia X hx (fun i hi => (free i hi).1)
  let g := Function.update f a X
  have fresh (i) (hi : i ∈ insert a A) : g i ≠ Y := by
    rcases mem_insert.mp hi with rfl|h
    · simpa [g] using ne
    exact fun e => (free i h).2 ((u i h).symm.trans e)
  obtain ⟨q,v⟩ := pin sym p ow iw Y hy fresh
  let l := Function.update g w Y
  refine ⟨pureLaw l,?_,?_⟩
  · intro D sub da dw j
    have eq : D = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro x h
      obtain ⟨b,out⟩ := mem_sdiff.mp (sub h)
      rcases mem_insert.mp b with e|t
      · exact dw (e ▸ h)
      rcases mem_insert.mp t with e|t
      · exact da (e ▸ h)
      exact out t)
    simpa only [eq,card_empty,pow_zero,StarEdge.mass,matchOn,notMem_empty,IsEmpty.forall_iff,
      implies_true,if_true] using (pureLaw l).total.le
  intro h ph
  have eq : l = h := by by_contra e;simp [pureLaw,e] at ph
  subst h
  exact ⟨q,(v _ (mem_insert_self _ _)).trans (Function.update_self _ _ _),
    Function.update_self _ _ _,fun i hi => (v i (mem_insert_of_mem hi)).trans (u i hi)⟩
theorem repair (tree : G.IsTree) (p : Patch G d B A a v r w z h)
    (sym : ∀ x y, y ∈ J x ↔ x ∈ J y)
    (pg : Placed G A J W f) (hx : X ∈ W) (hy : Y ∈ W) (ne : X ≠ Y)
    (free : ∀ i ∈ A, f i ≠ X ∧ f i ≠ Y)
    (buf : Buffer A B f J U W m) :
    Held G J W A B a w X Y f m := by
  obtain ⟨hr,rv,bv,va,ba⟩ := p.first
  obtain ⟨hh,hz,bz,zw,bw⟩ := p.second
  obtain ⟨vB,vo⟩ := mem_sdiff.mp bv
  obtain ⟨aB,ao⟩ := mem_sdiff.mp ba
  obtain ⟨zB,zo⟩ := mem_sdiff.mp bz
  obtain ⟨wB,wo⟩ := mem_sdiff.mp bw
  have l1 := link_step p.linked hr rv
  have l2 := link_step l1 (mem_insert_self _ _) va
  have h2 : h ∈ insert a (insert v A) := mem_insert_of_mem (mem_insert_of_mem hh)
  have l3 := link_step l2 h2 hz
  have l4 := link_step l3 (mem_insert_self _ _) zw
  have iso (i) (hi : i ∈ A) (e : G.Adj i a) : False :=
    vo ((unique_old tree l1 (mem_insert_self _ _) ao va i (mem_insert_of_mem hi) e) ▸ hi)
  have wi (i) (hi : i ∈ insert a (insert v A)) (e : G.Adj i w) : False :=
    zo ((unique_old tree l3 (mem_insert_self _ _) wo zw i (mem_insert_of_mem hi) e) ▸ hi)
  simp only [mem_insert,not_or] at ao zo wo
  have s : insert a A ⊆ insert a (insert v A) := insert_subset_insert a (subset_insert _ _)
  have ini := seed (m := m) sym pg ao.2 (by simp [wo]) iso (fun i hi => wi i (s hi)) hx hy ne free
  have f1 := addOne sym buf ini (by grind) (by have := p.sub;grind) (by simp) (by simp)
    (v := v) (by simp [vo,Ne.symm ao.1,Ne.symm wo.2.2.1]) r a (by
      intro i hi e
      rcases mem_insert.mp hi with rfl|u
      · exact (wi v (by simp) e.symm).elim
      rcases mem_insert.mp u with rfl|u
      · exact Or.inr rfl
      exact Or.inl (unique_old tree p.linked hr vo rv _ u e))
  rw [insert_comm v w,insert_comm v a] at f1
  have f2 := addOne sym buf f1 (by grind) (by have := p.sub;grind) (by simp) (by simp)
    (v := z) (by simp [zo,Ne.symm wo.1]) h w (by
      intro i hi e
      rcases mem_insert.mp hi with rfl|u
      · exact Or.inr rfl
      exact Or.inl (unique_old tree l2 h2 (by simp [zo]) hz _ u e))
  rw [insert_comm z w] at f2
  exact finish tree p.full sym buf f2 (by grind) (by have := p.sub;grind) (by simp) (by simp) l4
end
end StarTwig
namespace StarChoice
open StarWalk StarStop Finset Real
open scoped Classical
noncomputable section
variable {V I : Type} [Fintype V] [Fintype I] (p : Law V) {t c : ℝ}
omit [Fintype I] in
theorem compare (f g : V → ℝ) (le : ∀ v, 0 < p.p v → f v ≤ g v) :
    mean p f ≤ mean p g := by
  apply sum_le_sum
  intro v _
  rcases (p.pos v).eq_or_lt with e|e
  · simp [← e]
  exact mul_le_mul_of_nonneg_left (le v e) e.le
omit [Fintype I] in
theorem select (f : V → ℝ) : ∃ v, 0 < p.p v ∧ f v ≤ mean p f := by
  by_contra! h
  obtain ⟨x,hx⟩ := positive_term p.p (by rw [p.total];norm_num)
  have u : mean p (fun _ => mean p f) < mean p f := by
    apply sum_lt_sum
    · intro v _
      rcases (p.pos v).eq_or_lt with e|e
      · simp [← e]
      exact (mul_lt_mul_of_pos_left (h v e) e).le
    exact ⟨x,mem_univ _,mul_lt_mul_of_pos_left (h x hx) hx⟩
  rw [mean_const] at u
  exact lt_irrefl _ u
omit [Fintype I] in
theorem day (f : V → ℝ) (s : ℝ) (ht : 0 < t) (hc : 0 < c)
    (av : mean p f ≤ s)
    (diff : ∀ x, 0 < p.p x → ∀ y, 0 < p.p y → f x - f y ≤ c) :
    mean p (fun v => exp (t*f v)) ≤ exp (t*s)*exp ((t*c)^2/2) := by
  have z : mean p (fun v => f v - mean p f) = 0 := by
    unfold mean
    simp only [mul_sub,sum_sub_distrib,← sum_mul,p.total,one_mul,sub_self]
  have b (v) (hv : 0 < p.p v) : |f v - mean p f| ≤ c := by
    have l := compare p (fun _ => f v-c) f (fun y hy => by linarith [diff v hv y hy])
    have r := compare p f (fun _ => f v+c) (fun y hy => by linarith [diff y hy v hv])
    rw [mean_const] at l r
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine le_trans ?_ (mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left av ht.le))
    (hoeffding p _ t c hc z b) (sum_nonneg fun v _ => mul_nonneg (p.pos v) (exp_pos _).le) (exp_pos _).le)
  conv_rhs => rhs; rw [mean]
  rw [mean, mul_sum]
  exact sum_le_sum fun v _ => by
    rw [mul_left_comm,← exp_add,show t*mean p f+t*(f v-mean p f) = t*f v by ring]
def energy (t : ℝ) (s : I → ℝ) := ∑ i, exp (t*s i)
theorem choose (s : I → ℝ) (f : V → I → ℝ) (ht : 0 < t) (hc : 0 < c)
    (av : ∀ i, mean p (fun v => f v i) ≤ s i)
    (diff : ∀ i x, 0 < p.p x → ∀ y, 0 < p.p y → f x i - f y i ≤ c) :
    ∃ v, 0 < p.p v ∧ energy t (f v) ≤ energy t s*exp ((t*c)^2/2) := by
  obtain ⟨v,hv,e⟩ := select p (fun v => energy t (f v))
  refine ⟨v,hv,e.trans ?_⟩
  simp only [mean,energy,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_le_sum fun i _ => day p _ _ ht hc (av i) (diff i)
variable {A : ℝ} {n : ℕ}
def Safe (I : Type) [Fintype I] (n : ℕ) (c t A : ℝ) :=
  (Fintype.card I : ℝ)*exp (n*((t*c)^2/2)) < exp (t*A)
omit [Fintype V] in
theorem bound (ht : 0 < t) (budget : Safe I n c t A)
    (s : I → ℝ) (e : energy t s ≤ (Fintype.card I:ℝ)*exp (n*((t*c)^2/2))) (i) :
    s i < A := by
  exact (mul_lt_mul_iff_right₀ ht).mp (exp_lt_exp.mp
    (((single_le_sum (f := fun j => exp (t*s j)) (fun _ _ => (exp_pos _).le)
      (mem_univ i)).trans e).trans_lt budget))
omit [Fintype V] in
theorem azuma (hc : 0 < c) (ha : 0 < A) (hn : 0 < n)
    (small : (Fintype.card I:ℝ)*exp (-(A^2)/(2*n*c^2)) < 1) :
    Safe I n c (A/(n*c^2)) A := by
  unfold Safe
  rw [← div_lt_one (exp_pos _),mul_div_assoc,← exp_sub]
  rwa [show (n:ℝ)*((A/(n*c^2)*c)^2/2) - A/(n*c^2)*A = -(A^2)/(2*n*c^2) by field_simp; ring]
end
end StarChoice
namespace StarTwig
open StarBud StarFive Finset SimpleGraph
open scoped Classical
noncomputable section
variable {k n d : ℕ} {G : SimpleGraph (Fin k)} {x v : Fin k} (s : Levels G x)
open StarPins StarWalk StarEdge
variable {a w r h z : Fin k} {A B S : Finset (Fin k)}
    {J : Fin n → Finset (Fin n)} {W U : Finset (Fin n)}
    {X Y : Fin n} {f : Fin k → Fin n} {m : ℕ}
open StarLedger StarCredit StarChoice StarBridge
variable {g : Fin k → Fin n} {p : Law (Fin k → Fin n)}
def seen (S : Finset (Fin k)) (g : Fin k → Fin n) (x : Fin n) : ℝ :=
  if x ∈ S.image g then 1 else 0
def pinFee (X Y x : Fin n) : ℝ := if x = X ∨ x = Y then 1 else 0
theorem added (sp : Spread p S a w m)
    (fixed : ∀ g, 0 < p.p g → g a = X ∧ g w = Y) (x : Fin n) :
    mean p (fun g => seen S g x) ≤ pinFee X Y x + (S.card:ℝ)/m := by
  unfold pinFee
  split
  · refine (compare p _ (fun _ => 1) (fun y _ => by unfold seen;split <;> norm_num)).trans ?_
    rw [mean_const];exact le_add_of_nonneg_right (by positivity)
  rename_i ne
  rw [zero_add]
  let e := fun (i : Fin k) (g : Fin k → Fin n) => if g i = x then (1:ℝ) else 0
  have u (i) (hi : i ∈ S) : mean p (e i) ≤ 1/(m:ℝ) := by
    by_cases o : i ∈ ({a,w} : Finset (Fin k))
    · refine (compare p _ (fun _ => 0) ?_).trans (by rw [mean_const];positivity)
      intro g hg
      refine le_of_eq (if_neg ?_)
      intro eq
      rcases mem_insert.mp o with rfl|l
      · exact ne (Or.inl (eq.symm.trans (fixed g hg).1))
      rw [mem_singleton.mp l] at eq
      exact ne (Or.inr (eq.symm.trans (fixed g hg).2))
    have z := point sp i hi o x
    rw [mass_mean] at z
    exact (compare p _ _ (fun y _ => by unfold e;split_ifs <;> simp)).trans z
  refine (compare p _ (fun g => ∑ i ∈ S, e i g) ?_).trans ?_
  · intro g _
    have pos (i) (_ : i ∈ S) : 0 ≤ e i g := by unfold e;split <;> norm_num
    unfold seen
    split
    · rename_i h
      obtain ⟨i,hi,eq⟩ := mem_image.mp h
      exact (show (1:ℝ) = e i g from (if_pos eq).symm).trans_le (single_le_sum pos hi)
    exact sum_nonneg pos
  simp only [mean,mul_sum]
  rw [sum_comm]
  exact (sum_le_sum u).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_one_div])
theorem account (pt : Patch G d B A a v r w z h) (deg : G.maxDegree ≤ d)
    (inj : Set.InjOn g ↑B) (old : ∀ i ∈ A, g i = f i) (x : Fin n) (Y : Finset (Fin n)) :
    row (physical G A f) x Y ≤ row (physical G B g) x Y ∧
    row (physical G B g) x Y ≤ row (physical G A f) x Y +
      d*(seen (B \ A) g x + earned A f (mark {r,h}) x) := by
  constructor
  · refine Nat.cast_le.mpr (card_le_card fun y u => ?_)
    obtain ⟨t,l⟩ := mem_inter.mp u
    obtain ⟨ne,i,hi,j,hj,e,u,v⟩ := (mem_neighborFinset _ _ _).mp t
    exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ⟨ne,i,pt.sub hi,j,pt.sub hj,e,
      (old _ hi).trans u,(old _ hj).trans v⟩,l⟩
  have ep (i) (_ : i ∈ A) : 0 ≤ if f i = x then mark {r,h} i else 0 := by
    unfold mark
    split_ifs <;> norm_num
  have ee : earned A f (mark {r,h}) x = ∑ i ∈ A, if f i = x then mark {r,h} i else 0 := by
    apply sum_congr rfl
    intro i _
    split_ifs <;> rfl
  rw [ee]
  have sp : 0 ≤ seen (B \ A) g x := by unfold seen;split <;> norm_num
  have cap : row (physical G B g) x Y ≤ d :=
    Nat.cast_le.mpr ((card_le_card inter_subset_left).trans
      ((card_neighborFinset_eq_degree _ _).trans_le (StarLink.physicalDegree _ _ _ inj deg _)))
  by_cases c : 1 ≤ seen (B \ A) g x + (∑ i ∈ A, if f i = x then mark {r,h} i else 0)
  · exact cap.trans (le_add_of_nonneg_of_le (Nat.cast_nonneg _)
      (le_mul_of_one_le_right (Nat.cast_nonneg _) c))
  apply le_add_of_le_of_nonneg _ (mul_nonneg (Nat.cast_nonneg _) (add_nonneg sp (sum_nonneg ep)))
  refine Nat.cast_le.mpr (card_le_card fun y u => ?_)
  obtain ⟨t,l⟩ := mem_inter.mp u
  obtain ⟨ne,i,hi,j,hj,e,u,yj⟩ := (mem_neighborFinset _ _ _).mp t
  have ia : i ∈ A := by
    by_contra o
    apply c
    exact le_add_of_le_of_nonneg (le_of_eq (if_pos
      (mem_image.mpr ⟨i,mem_sdiff.mpr ⟨hi,o⟩,u⟩)).symm) (sum_nonneg ep)
  have ja : j ∈ A := by
    by_contra o
    have mark' : i ∈ ({r,h} : Finset _) := by
      simpa using pt.boundary j (mem_sdiff.mpr ⟨hj,o⟩) i ia e.symm
    have single := single_le_sum ep ia
    rw [if_pos ((old i ia).symm.trans u),mark,if_pos mark'] at single
    exact c (le_add_of_nonneg_of_le sp single)
  exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ⟨ne,i,ia,j,ja,e,
    (old _ ia).symm.trans u,(old _ ja).symm.trans yj⟩,l⟩
end
end StarTwig
namespace StarTwig
open StarBud StarFive Finset SimpleGraph
open scoped Classical
noncomputable section
variable {k n d : ℕ} {G : SimpleGraph (Fin k)} {x v : Fin k} (s : Levels G x)
open StarPins StarWalk StarEdge
variable {a w r h z : Fin k} {A B S : Finset (Fin k)}
    {J : Fin n → Finset (Fin n)} {W U : Finset (Fin n)}
    {X Y : Fin n} {f : Fin k → Fin n} {m : ℕ}
open StarLedger StarCredit StarChoice StarBridge
variable {g : Fin k → Fin n} {p : Law (Fin k → Fin n)}
def surcharge (d m : ℕ) (l : ℕ) (X Y x : Fin n) (E : ℝ) :=
  d*(pinFee X Y x + (l:ℝ)/m + E)
theorem fuse (pt : Patch G d B A a v r w z h) (deg : G.maxDegree ≤ d)
    (law : ∀ f, 0 < p.p f → Held G J W A B a w X Y f m)
    {E : ℝ} (parents : ∀ x, mean p (fun f => earned A f (mark {r,h}) x) ≤ E) :
    ∃ q : Law (Fin k → Fin n), (∀ g, 0 < q.p g → Placed G B J W g ∧ g a = X ∧ g w = Y) ∧
      ∀ x D, let lo := mean p (fun f => row (physical G A f) x D)
             let hi := mean q (fun g => row (physical G B g) x D)
             lo ≤ hi ∧ hi ≤ lo + surcharge d m (B \ A).card X Y x E := by
  let K := fun f => if e : 0 < p.p f then (law f e).choose else pureLaw f
  have spec (f) (hf : 0 < p.p f) : Spread (K f) (B \ A) a w m ∧
      ∀ g, 0 < (K f).p g → Placed G B J W g ∧ g a = X ∧ g w = Y ∧ ∀ i ∈ A, g i = f i := by
    rw [show K f = _ from dif_pos hf]
    exact (law f hf).choose_spec
  refine ⟨StarWalk.advance p K (fun _ g => g),?_,?_⟩
  · intro g hg
    obtain ⟨u,b,e,l,rfl⟩ := StarFlow.stepWitness p K (fun _ y => y) g hg
    obtain ⟨t,i,j,_⟩ := (spec u e).2 b l
    exact ⟨t,i,j⟩
  intro x D
  dsimp only
  rw [transition]
  let l := fun f => row (physical G A f) x D
  let t := fun g => row (physical G B g) x D
  let M := fun f => earned A f (mark {r,h}) x
  let R := pinFee X Y x + ((B \ A).card:ℝ)/m
  constructor
  · refine compare p _ _ (fun f hf => ?_)
    rw [← mean_const (K f) (row (physical G A f) x D)]
    apply StarChoice.compare
    intro g hg
    obtain ⟨good,_,_,old⟩ := (spec f hf).2 g hg
    exact (account pt deg good.inj old x D).1
  have up (f) (hf : 0 < p.p f) :
      mean (K f) t ≤ l f + (d:ℝ)*(R + M f) := by
    have v : mean (K f) (fun g => seen (B \ A) g x) ≤ R :=
      added (spec f hf).1 (fun g hg => by
        obtain ⟨_,u,v,_⟩ := (spec f hf).2 g hg
        exact ⟨u,v⟩) x
    refine (compare (K f) t (fun g => l f + d*(seen (B \ A) g x + M f)) ?_).trans ?_
    · intro g hg
      obtain ⟨good,_,_,old⟩ := (spec f hf).2 g hg
      exact (account pt deg good.inj old x D).2
    rw [show mean (K f) (fun g => l f + d*(seen (B \ A) g x + M f)) =
        l f + d*(mean (K f) (fun g => seen (B \ A) g x) + M f) by
          simp only [mean,mul_add,sum_add_distrib,← sum_mul,Law.total,one_mul]
          rw [mul_sum];simp only [mul_left_comm]]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add v le_rfl) (Nat.cast_nonneg _))
  refine (compare p _ _ up).trans ?_
  change mean p (fun f => l f + d*(R+M f)) ≤ mean p l + d*(R+E)
  rw [show mean p (fun f => l f + d*(R+M f)) = mean p l + d*(R+mean p M) by
    simp only [mean,mul_add,sum_add_distrib,← sum_mul,Law.total,one_mul]
    rw [mul_sum];simp only [mul_left_comm]]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl (parents x)) (Nat.cast_nonneg _))
end
end StarTwig
namespace StarTwig
open StarBud StarFive Finset SimpleGraph
open scoped Classical
noncomputable section
variable {k n d : ℕ} {G : SimpleGraph (Fin k)} {x v : Fin k} (s : Levels G x)
open StarPins StarWalk StarEdge
variable {a w r h z : Fin k} {A B S : Finset (Fin k)}
    {J : Fin n → Finset (Fin n)} {W U : Finset (Fin n)}
    {X Y : Fin n} {f : Fin k → Fin n} {m : ℕ}
open StarLedger StarCredit StarChoice StarBridge
variable {g : Fin k → Fin n} {p : Law (Fin k → Fin n)}
open StarHost StarSum StarLocal
def charge (d m : ℕ) (l : ℕ) (X Y x : Fin n) (M g N : ℝ) :=
  surcharge d m l X Y x (2/M+delta g N)
def target (G : SimpleGraph (Fin k)) (A : Finset (Fin k)) (P : Finset (Fin n)) (x : Fin n) :=
  if x ∈ P then StarBridge.vol G A/P.card else 0
theorem owner (tree : G.IsTree) (pt : Patch G d B A a v r w z h)
    (deg : G.maxDegree ≤ d) (hd : 1 ≤ d)
    (J : Fin n → Finset (Fin n)) (W P : Finset (Fin n))
    (hx : X ∈ W) (hy : Y ∈ W) (ne : X ≠ Y) (sub : P ⊆ W) (px : X ∉ P) (py : Y ∉ P)
    {K R : ℕ} {β γ α g u D : ℝ} (kp : 2 ≤ K)
    (reg : Regime β γ α g u D) (num : Numeric d K R β γ α g 3 n)
    (many : 2880 < exponent g α (width d K)^5*n)
    (sym : ∀ x y, y ∈ J x ↔ x ∈ J y)
    (high : ∀ x, |frac univ (J x)-D| ≤ u)
    (co : ∀ x y, 3/2*γ+5*g ≤ frac univ (J x ∩ J y))
    (exc : (n:ℝ)-P.card ≤ g*n) (space : α*n ≤ (P.card:ℝ)-A.card)
    (mp : 0 < m) (extra : ((B \ A).card:ℝ)+m ≤ 3/2*γ*(α*n)) :
    ∃ q : Law (Fin k → Fin n), (∀ l, 0 < q.p l → Placed G B J W l ∧ l a = X ∧ l w = Y) ∧
      (∀ x, let y := mean q (fun l => ((physical G B l).degree x:ℝ))
            target G A P x - d*delta g n ≤ y ∧
            y ≤ target G A P x + d*delta g n + charge d m (B \ A).card X Y x P.card g n) ∧
      ∀ x F, mean q (fun l => row (physical G B l) x F) ≤
        (F.card:ℝ)*(StarLedger.tariff d K β γ α g u D n P.card A.card / (1-1/(4*(n:ℝ)^2))) +
          exterior d K g n P.card A.card + charge d m (B \ A).card X Y x P.card g n := by
  obtain ⟨p,ok,res,marks,me,rows⟩ := ordinaryPlus (I := Empty) tree pt.linked
    ⟨r,pt.first.1⟩ deg hd kp J P (fun _ => ∅) reg num many sym high co exc space (by simp)
  have law (f) (hf : 0 < p.p f) : Held G J W A B a w X Y f m := by
    obtain ⟨U,s,t,e⟩ := res f hf
    have u := ok f hf
    exact repair tree pt sym ⟨u.inj,fun i hi => sub (u.inside i hi),u.edges⟩ hx hy ne
      (fun i hi => ⟨fun eq => px (eq ▸ u.inside i hi),fun eq => py (eq ▸ u.inside i hi)⟩)
      (U := U) ⟨mp,s.trans sub,t,fun x y => by exact_mod_cast extra.trans (e x y)⟩
  have parents (x) : mean p (fun f => earned A f (mark {r,h}) x) ≤ 2/(P.card:ℝ)+delta g n := by
    refine (marks {r,h} x).trans (add_le_add (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) le_rfl)
    exact_mod_cast (card_insert_le r ({h} : Finset _)).trans (by simp)
  obtain ⟨q,u,lift⟩ := fuse pt deg law parents
  refine ⟨q,u,?_,fun x F => (lift x F).2.trans (add_le_add (rows x F) le_rfl)⟩
  intro x
  have e := lift x univ
  simp only [row,inter_univ,card_neighborFinset_eq_degree] at e
  have l := abs_le.mp (me x)
  unfold target charge
  dsimp only
  constructor <;> linarith only [e.1,e.2,l.1,l.2]
end
end StarTwig
namespace StarTrack
open StarChoice Finset SimpleGraph StarWalk StarLedger
open scoped Classical
noncomputable section
variable {n d : ℕ} {J C : SimpleGraph (Fin n)} {V : Type} [Fintype V]
def common (J : SimpleGraph (Fin n)) (x y : Fin n) := J.neighborFinset x ∩ J.neighborFinset y
def joint (J : SimpleGraph (Fin n)) (x y : Fin n) : ℝ := (common J x y).card
def val (J : SimpleGraph (Fin n)) (x : Fin n) : ℝ := J.degree x
theorem remove (h : C ≤ J) (x : Fin n) : val (J \ C) x = val J x - val C x := by
  have e : (C.neighborFinset x) ⊆ J.neighborFinset x := by
    intro y hy
    exact (J.mem_neighborFinset _ _).mpr (h ((C.mem_neighborFinset _ _).mp hy))
  have t := card_sdiff_add_card_eq_card e
  rw [← neighborFinset_sdiff,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,
    card_neighborFinset_eq_degree] at t
  apply eq_sub_iff_add_eq.mpr
  unfold val
  norm_cast
  convert t using 2
  congr 1
  exact Subsingleton.elim _ _
theorem pair (J C : SimpleGraph (Fin n)) (x y) :
    joint J x y - row C x (common J x y) - row C y (common J x y) ≤ joint (J \ C) x y ∧
    joint (J \ C) x y ≤ joint J x y := by
  let A := common J x y
  let L := C.neighborFinset x ∩ A
  let R := C.neighborFinset y ∩ A
  have e : common (J \ C) x y = A \ (L ∪ R) := by
    ext z
    simp only [common,neighborFinset_sdiff,mem_inter,mem_sdiff,mem_union,L,R,A]
    tauto
  unfold joint
  rw [e]
  constructor
  · have lo : (A \ (L ∪ R)).card + (L.card + R.card) ≥ A.card :=
      (card_le_card_sdiff_add_card (s := A) (t := L ∪ R)).trans (Nat.add_le_add_left (card_union_le _ _) _)
    have b : (A.card:ℝ) ≤ (A \ (L ∪ R)).card + ((L.card:ℝ) + R.card) := by exact_mod_cast lo
    change (A.card:ℝ) - L.card - R.card ≤ _
    linarith
  exact Nat.cast_le.mpr (card_le_card sdiff_subset)
theorem expectedPair (p : Law V) (J : SimpleGraph (Fin n)) (C : V → SimpleGraph (Fin n))
    {π : ℝ} {r : Fin n → ℝ} (h : ∀ x Y, mean p (fun v => row (C v) x Y) ≤ (Y.card:ℝ)*π+r x) (x y) :
    (1-2*π)*joint J x y - (r x + r y) ≤ mean p (fun v => joint (J \ C v) x y) := by
  have a := compare p (fun v => joint J x y - row (C v) x (common J x y) -
    row (C v) y (common J x y)) _ (fun v _ => (pair J (C v) x y).1)
  have l := h x (common J x y)
  have u := h y (common J x y)
  simp only [mean,mul_sub,sum_sub_distrib,← sum_mul,p.total,one_mul] at a
  unfold mean at l u ⊢
  unfold joint at *
  linarith only [a,l,u]
end
end StarTrack
namespace StarTrack
open StarChoice Finset SimpleGraph StarWalk StarLedger
open scoped Classical
noncomputable section
variable {n d : ℕ} {J C : SimpleGraph (Fin n)} {V : Type} [Fintype V]
structure Guide (n : ℕ) where
  lo : Fin n → ℝ
  hi : Fin n → ℝ
  h : Fin n → ℝ
  w : ℝ
  pos : 0 < w
abbrev Test (n : ℕ) := (Fin n ⊕ Fin n) ⊕ (Fin n × Fin n)
def score (a : Guide n) (J : SimpleGraph (Fin n)) : Test n → ℝ
  | .inl (.inl x) => a.lo x - val J x
  | .inl (.inr x) => val J x - a.hi x
  | .inr (x,y) => a.h x + a.h y - joint J x y / a.w
def Within (a : Guide n) (J : SimpleGraph (Fin n)) (A : ℝ) :=
  (∀ x, a.lo x - A < val J x ∧ val J x < a.hi x + A) ∧
  ∀ x y, (a.h x + a.h y-A)*a.w < joint J x y
theorem within {a : Guide n} {A : ℝ} (h : ∀ i, score a J i < A) : Within a J A := by
  constructor
  · intro x
    have l := h (.inl (.inl x))
    have u := h (.inl (.inr x))
    simp only [score] at l u
    constructor <;> linarith
  intro x y
  rw [← lt_div_iff₀ a.pos]
  have e := h (.inr (x,y))
  simp only [score] at e
  linarith
structure Step (a b : Guide n) (J : SimpleGraph (Fin n))
    (C : V → SimpleGraph (Fin n)) (p : Law V) (c : ℝ) : Prop where
  small : ∀ v, 0 < p.p v → C v ≤ J
  range : ∀ v, 0 < p.p v → ∀ x, val (C v) x ≤ c ∧ 2*val (C v) x ≤ c*b.w
  deg : ∀ x, a.hi x - b.hi x ≤ mean p (fun v => val (C v) x) ∧
    mean p (fun v => val (C v) x) ≤ a.lo x - b.lo x
  rows : ∃ (π : ℝ) (r : Fin n → ℝ), b.w ≤ a.w*(1-2*π) ∧ (∀ x, (a.h x-b.h x)*b.w ≥ r x) ∧
    ∀ x Y, mean p (fun v => row (C v) x Y) ≤ (Y.card:ℝ)*π+r x
variable {a b : Guide n} {c : ℝ} {F : V → SimpleGraph (Fin n)} {p : Law V}
    (w : Step a b J F p c)
include w
theorem Step.expected (i : Test n) :
    mean p (fun v => score b (J \ F v) i) ≤ score a J i := by
  rcases i with (x|x)|⟨x,y⟩
  · refine (compare p _ (fun v => b.lo x - val J x + val (F v) x)
      (fun v hv => by rw [score,remove (w.small v hv)];linarith)).trans ?_
    simp only [mean,mul_add,sum_add_distrib,← sum_mul,p.total,one_mul,score]
    have u := (w.deg x).2
    unfold mean at u
    linarith
  · refine (compare p _ (fun v => val J x - b.hi x - val (F v) x)
      (fun v hv => by rw [score,remove (w.small v hv)];linarith)).trans ?_
    simp only [mean,mul_sub,sum_sub_distrib,← sum_mul,p.total,one_mul,score]
    have u := (w.deg x).1
    unfold mean at u
    linarith
  obtain ⟨π,r,scale,fee,h⟩ := w.rows
  have g := expectedPair p J F h x y
  have z : joint J x y / a.w * b.w ≤ (1-2*π)*joint J x y := by
    rw [div_mul_eq_mul_div,div_le_iff₀ a.pos]
    convert mul_le_mul_of_nonneg_left scale (show 0 ≤ joint J x y from Nat.cast_nonneg _) using 1
    ring
  simp only [score,mean,mul_sub,sum_sub_distrib,← sum_mul,p.total,one_mul,← mul_div_assoc]
  rw [sub_le_comm]
  conv_rhs => simp only [div_eq_mul_inv,← sum_mul]; rw [← div_eq_mul_inv]
  rw [le_div_iff₀ b.pos]
  unfold mean at g
  linarith only [g,z,fee x,fee y]
theorem Step.diff (i : Test n) (v) (hv : 0 < p.p v) (u) (hu : 0 < p.p u) :
    score b (J \ F v) i - score b (J \ F u) i ≤ c := by
  rcases i with (x|x)|⟨x,y⟩
  · rw [score,score,remove (w.small v hv),remove (w.small u hu)]
    linarith [(w.range v hv x).1,show 0 ≤ val (F u) x from Nat.cast_nonneg _]
  · rw [score,score,remove (w.small v hv),remove (w.small u hu)]
    linarith [(w.range u hu x).1,show 0 ≤ val (F v) x from Nat.cast_nonneg _]
  have z (l) : 2*row (F v) l (common J x y) ≤ c*b.w := by
    refine le_trans ?_ (w.range v hv l).2
    exact mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ((card_le_card inter_subset_left).trans_eq (card_neighborFinset_eq_degree _ _)))
      (by norm_num)
  simp only [score,sub_sub_sub_cancel_left,← sub_div]
  rw [div_le_iff₀ b.pos]
  linarith [z x,z y,(pair J (F v) x y).1,(pair J (F u) x y).2]
end
end StarTrack
namespace StarTrack
open StarChoice Finset SimpleGraph StarWalk StarLedger
open scoped Classical
noncomputable section
variable {n d : ℕ} {J C : SimpleGraph (Fin n)} {V : Type} [Fintype V]
open Real
def Ready (a b : Guide n) (J : SimpleGraph (Fin n))
    (work : SimpleGraph (Fin n) → Prop) (c : ℝ) :=
  ∃ (V : Type) (_ : Fintype V) (F : V → SimpleGraph (Fin n)) (p : Law V),
    Step a b J F p c ∧ ∀ v, 0 < p.p v → work (F v)
theorem path {r : ℕ} (a : ℕ → Guide n) (J : SimpleGraph (Fin n))
    (job : ℕ → SimpleGraph (Fin n) → Prop)
    {c t A : ℝ} (hc : 0 < c) (ht : 0 < t) (budget : Safe (Test n) r c t A)
    (start : ∀ i, score (a 0) J i ≤ 0)
    (step : ∀ j < r, ∀ H : ℕ → SimpleGraph (Fin n), H 0 = J →
      (∀ i < j, ∃ C, job i C ∧ C ≤ H i ∧ H (i+1) = H i \ C) →
      Within (a j) (H j) A → Ready (a j) (a (j+1)) (H j) (job j) c) :
    ∃ H : ℕ → SimpleGraph (Fin n), H 0 = J ∧ (∀ j ≤ r, Within (a j) (H j) A) ∧
      ∀ j < r, ∃ C, job j C ∧ C ≤ H j ∧ H (j+1) = H j \ C := by
  let M := fun j : ℕ => (Fintype.card (Test n):ℝ)*exp (j*((t*c)^2/2))
  have stay (j : ℕ) (hj : j ≤ r) (D) (e : energy t (score (a j) D) ≤ M j) :
      Within (a j) D A := by
    apply within
    refine StarChoice.bound ht budget _ (e.trans ?_)
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hj) (by positivity))) (Nat.cast_nonneg _)
  have reach (k : ℕ) (hk : k ≤ r) :
      ∃ H : ℕ → SimpleGraph (Fin n), H 0 = J ∧ (∀ j ≤ k, Within (a j) (H j) A) ∧
        (∀ j < k, ∃ C, job j C ∧ C ≤ H j ∧ H (j+1) = H j \ C) ∧ energy t (score (a k) (H k)) ≤ M k := by
    induction k with
    | zero =>
      have e : energy t (score (a 0) J) ≤ M 0 := by
        have h := sum_le_sum (s := univ) (fun i _ => exp_le_one_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos ht.le (start i)))
        simpa [energy,M] using h
      refine ⟨fun _ => J,rfl,?_,fun _ hj => (Nat.not_lt_zero _ hj).elim,e⟩
      intro j hj
      obtain rfl := Nat.eq_zero_of_le_zero hj
      exact stay 0 hk J e
    | succ k ih =>
      obtain ⟨H,z,hist,acts,e⟩ := ih (by omega)
      obtain ⟨V,inst,F,p,w,ok⟩ := step k hk H z acts (hist k le_rfl)
      obtain ⟨v,hv,he⟩ := StarChoice.choose p (score (a k) (H k))
        (fun v => score (a (k+1)) (H k \ F v)) ht hc w.expected w.diff
      let D := H k \ F v
      have next : energy t (score (a (k+1)) D) ≤ M (k+1) := by
        refine he.trans ((mul_le_mul_of_nonneg_right e (exp_pos _).le).trans_eq ?_)
        simp only [M,Nat.cast_add,Nat.cast_one,add_mul,one_mul,exp_add,mul_assoc]
      let H' := Function.update H (k+1) D
      have old (i : ℕ) (hi : i ≤ k) : H' i = H i := Function.update_of_ne (by omega) _ _
      have new : H' (k+1) = D := Function.update_self _ _ _
      refine ⟨H',(old 0 (by omega)).trans z,?_,?_,by rw [new];exact next⟩
      · intro j hj
        rcases hj.eq_or_lt with rfl|lt
        · rw [new];exact stay _ hk D next
        rw [old j (by omega)]
        exact hist j (by omega)
      intro j hj
      rw [old j (by omega)]
      rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|lt
      · exact ⟨F v,ok v hv,w.small v hv,new⟩
      rw [old _ lt]
      exact acts j lt
  obtain ⟨H,z,l,u,_⟩ := reach r le_rfl
  exact ⟨H,z,l,u⟩
end
end StarTrack
namespace StarBridge
open StarLink StarBud SimpleGraph StarEarly Finset
open scoped Classical
noncomputable section
variable {n d q k : ℕ} {η : ℝ} {S : Finset ℕ} {G : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)} {R : Supply d G S}
def demand (S : Finset ℕ) := ∑ j ∈ S, (j-1)
def deficit (S : Finset ℕ) (n : ℕ) : ℝ := ((n.choose 2 - demand S : ℕ) : ℝ)/n.choose 2
theorem capacity (n : ℕ) :
    ∑ k ∈ range (n+1), (k-1) = n.choose 2 ∧ 2*n.choose 2 = n*(n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : n.choose 1 = n := Nat.choose_one_right n
    rw [sum_range_succ,Nat.choose_succ_succ,ih.1,e,Nat.add_sub_cancel]
    constructor
    · exact Nat.add_comm _ _
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      nlinarith [ih.2]
theorem feasible (sub : S ⊆ Icc 2 n) : demand S ≤ n.choose 2 := by
  rw [← (capacity n).1]
  exact sum_le_sum_of_subset (fun x h => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (sub h)).2))
theorem normalize (sub : S ⊆ Icc 2 n) (hn : 2 ≤ n) :
    2*(demand S:ℝ)/n = (1-deficit S n)*(n-1) := by
  have h : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have u : (0:ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos hn
  have z : 2*(n.choose 2:ℝ) = n*((n:ℝ)-1) := by
    have w := congrArg (Nat.cast : ℕ → ℝ) (capacity n).2
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ n)] at w
    norm_num at w
    exact w
  unfold deficit
  rw [Nat.cast_sub (feasible sub)]
  field_simp
  linear_combination (demand S:ℝ) * z
theorem requests (R : Supply d G S) : ∑ j, (R.I j).card = n-1 := by
  have z := sum_fiberwise_of_maps_to (s := range (n-1)) (t := univ) (g := R.o)
    (fun _ _ => mem_univ _) (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one,card_range] at z
  exact z
theorem minimum (P : Cores R T) (tr : ∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d) :
    demand S ≤ (∑ j, (P.C j).edgeFinset.card) + (d+2)*(n-1) := by
  have loc (j : S) : j.val-1 ≤ (P.C j).edgeFinset.card + (R.I j).card*(d+2) := by
    let h := fun i => (leaves (T j) (P.c j i) (P.a j i)).card-1
    have cnt (i) (hi : i ∈ R.I j) :
        (leaves (T j) (P.c j i) (P.a j i)).card = h i + 1 ∧ h i ≤ d := by
      obtain ⟨_,_,_,_,_⟩ := ((P.carve j).bud i hi).size (tr j j.property).2
      unfold h
      omega
    obtain ⟨g,m⟩ := (P.carve j).label (P.f j) (P.inj j)
    exact StarLimit.cutCount (T j) (tr j j.property).1 (P.C j) g R.a h (R.I j)
      (fun i hi => (cnt i hi).2) (fun e => (exactEdges (P.carve j) m (P.atA j)
        (fun i hi => (cnt i hi).1) e).mp)
  have z := sum_le_sum (s := univ) (fun j _ => loc j)
  rw [sum_add_distrib,← sum_mul,requests,mul_comm (n-1)] at z
  unfold demand
  rw [← sum_attach S (fun i => i-1)]
  exact z
end
end StarBridge
namespace StarBridge
open StarLink StarBud SimpleGraph StarEarly Finset
open scoped Classical
noncomputable section
variable {n d q k : ℕ} {η : ℝ} {S : Finset ℕ} {G : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)} {R : Supply d G S}
def average (C : S → SimpleGraph (Fin n)) := 2*(∑ j, ((C j).edgeFinset.card:ℝ))/n
def slack (S : Finset ℕ) (η : ℝ) (d n : ℕ) :=
  (13*η/2 - η^2)*n - (1 - deficit S n) - 2*(d+2:ℝ)*(n-1)/n
theorem tolerance (P : Cores R T) (sub : S ⊆ Icc 2 n) (hn : 2 ≤ n)
    (tr : ∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d) (x : Fin n)
    (upper : |(G.degree x:ℝ) - (1-deficit S n+3/2*η)*n| ≤ η^2*n) :
    slack S η d n ≤ average P.C - G.degree x + 8*η*n := by
  have z : (demand S:ℝ) ≤ (∑ j, ((P.C j).edgeFinset.card:ℝ)) + (d+2:ℝ)*(n-1) := by
    have w := Nat.cast_le (α := ℝ) |>.mpr (minimum P tr)
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ n)] at w
    push_cast at w
    exact w
  have y := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℝ) ≤ 2))
    (Nat.cast_nonneg n)
  rw [normalize sub hn,mul_add,add_div,← mul_assoc (2:ℝ) (d+2:ℝ)] at y
  unfold slack average
  linarith [ (abs_le.mp upper).2 ]
theorem five (S : Finset ℕ) (hn : 2 ≤ n) (ep : 0 < η) (eu : η ≤ 1/1000)
    (big : 1+2*(d+2:ℝ) ≤ η*n) : 5*η*n ≤ slack S η d n := by
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h : 2*(d+2:ℝ)*(n-1)/n ≤ 2*(d+2:ℝ) := by
    rw [div_le_iff₀ np]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity)
  have w : 0 ≤ deficit S n := by unfold deficit; positivity
  have b : η^2 ≤ η/2 := by nlinarith
  unfold slack
  linarith [mul_le_mul_of_nonneg_right b np.le]
def residual (J : SimpleGraph (Fin n)) (C : S → SimpleGraph (Fin n))
    (rank : S → ℕ) (j : S) :=
  J \ (⨆ i : {i : S // rank i < rank j}, C i.val)
theorem disjointStep (J : SimpleGraph (Fin n)) (C : S → SimpleGraph (Fin n))
    (rank : S → ℕ) {i j : S} (lt : rank i < rank j) (step : C j ≤ residual J C rank j) :
    Disjoint (C i).edgeSet (C j).edgeSet := by
  refine Set.disjoint_left.mpr fun e a b => ?_
  induction e using Sym2.inductionOn with
  | _ x y =>
    exact (step (show (C j).Adj x y from b)).2
      ((le_iSup (fun t : {t : S // rank t < rank j} => C t.val) ⟨i,lt⟩)
        (show (C i).Adj x y from a))
theorem finish (U : Start d q G S T) (sub : S ⊆ Icc 2 n) (hn : 2 ≤ n)
    (tr : ∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d)
    (ep : 0 < η) (eu : η ≤ 1/1000) (big : 1+2*(d+2:ℝ) ≤ η*n)
    (upper : ∀ x, |(G.degree x:ℝ) - (1-deficit S n+3/2*η)*n| ≤ η^2*n)
    (Z : ∀ j, Shape U.R T j) (f : ∀ j : S, Fin j → Fin n)
    (ok : ∀ j, (Z j).Fits (f j)) (rank : S → ℕ) (one : Function.Injective rank)
    (pre : ∀ j : S, j.val ∈ front S n (n/q/d) → (Z j).C (f j) = U.F j)
    (step : ∀ j, (Z j).C (f j) ≤ residual (G \ U.R.D) (fun i => (Z i).C (f i)) rank j)
    (gain : ∀ x, average (fun j => (Z j).C (f j)) - 5*η*n ≤
      ∑ j, (((Z j).C (f j)).degree x:ℝ)) :
    Continue U η ∧ Result d η n G S T := by
  obtain ⟨P,e⟩ := assembleCores Z f ok
  have eq := funext e
  rw [← eq] at gain
  have deg := fun k hk => (tr k hk).2
  suffices w : Continue U η from ⟨w,complete U deg w⟩
  have st (j) : P.C j ≤ residual (G \ U.R.D) P.C rank j := by rw [eq];exact step j
  have dis (i j : S) (h : i ≠ j) : Disjoint (P.C i).edgeSet (P.C j).edgeSet := by
    rcases lt_or_gt_of_ne (one.ne h) with lt|lt
    · exact disjointStep _ P.C rank lt (st j)
    exact (disjointStep _ P.C rank lt (st i)).symm
  have old (j : S) (h : j.val ∈ front S n (n/q/d)) : P.C j = U.F j := (e j).trans (pre j h)
  refine ⟨P,old,?_,fun j l h _ _ => dis j l (fun u => h.ne (congrArg Subtype.val u)),?_⟩
  · intro j hj
    refine ⟨fun _ _ a => (st j a).1,fun i hi => ?_⟩
    let l : S := ⟨i,(mem_filter.mp hi).1⟩
    rw [← old l hi]
    exact dis j l (fun u => hj (u.symm ▸ (show l.val ∈ front S n (n/q/d) from hi)))
  intro x
  have bound : average P.C - 5*η*n ≤ ∑ j, ((P.C j).degree x:ℝ) := by
    refine (gain x).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
    rw [e j]
  linarith only [debit P deg x, bound, (five S hn ep eu big).trans (tolerance P sub hn tr x (upper x))]
end
end StarBridge
namespace StarBridge
open StarLink StarBud SimpleGraph StarEarly Finset
open scoped Classical
noncomputable section
variable {n d q k : ℕ} {η : ℝ} {S : Finset ℕ} {G : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)} {R : Supply d G S}
open StarTrack StarChoice StarWalk
theorem calendarSum (H : ℕ → SimpleGraph (Fin n)) (C : S → SimpleGraph (Fin n))
    (rank : S → ℕ) (one : Function.Injective rank) (limit : ∀ j, rank j < S.card)
    (small : ∀ j, C j ≤ H (rank j)) (next : ∀ j, H (rank j+1) = H (rank j) \ C j)
    (x : Fin n) :
    (∑ j, ((C j).degree x:ℝ)) = val (H 0) x - val (H S.card) x := by
  have eq : univ.image rank = range S.card := eq_of_subset_of_card_le
    (image_subset_iff.mpr (fun j _ => mem_range.mpr (limit j)))
    (by simp [card_image_of_injective _ one])
  have diff (j) : ((C j).degree x:ℝ) = val (H (rank j)) x - val (H (rank j+1)) x := by
    rw [next j,StarTrack.remove (small j),sub_sub_cancel]
    rfl
  simp_rw [diff]
  have z := sum_range_sub' (fun i => val (H i) x) S.card
  rw [← eq,sum_image one.injOn] at z
  exact z
def task (U : Start d q G S T) (Z : ∀ j, Shape U.R T j) (rank : S → ℕ)
    (r : ℕ) (C : SimpleGraph (Fin n)) :=
  ∀ j, rank j = r → (∃ f, (Z j).Fits f ∧ (Z j).C f = C) ∧
      (j.val ∈ front S n (n/q/d) → C = U.F j)
def massRef (Z : ∀ j, Shape R T j) := (∑ j : S, StarBridge.vol (T j) (Z j).B)/n
theorem trajectory (U : Start d q G S T) (sub : S ⊆ Icc 2 n) (hn : 2 ≤ n)
    (tr : ∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d)
    (ep : 0 < η) (eu : η ≤ 1/1000) (big : 1+2*(d+2:ℝ) ≤ η*n)
    (upper : ∀ x, |(G.degree x:ℝ) - (1-deficit S n+3/2*η)*n| ≤ η^2*n)
    (Z : ∀ j, Shape U.R T j) (rank : S → ℕ) (one : Function.Injective rank)
    (limit : ∀ j, rank j < S.card)
    (a : ℕ → Guide n) (J : SimpleGraph (Fin n)) (subJ : J ≤ G \ U.R.D)
    {c t A : ℝ} (hc : 0 < c) (ht : 0 < t) (budget : Safe (Test n) S.card c t A)
    (start : ∀ i, score (a 0) J i ≤ 0)
    (step : ∀ j < S.card, ∀ H : ℕ → SimpleGraph (Fin n), H 0 = J →
      (∀ i < j, ∃ C, task U Z rank i C ∧ C ≤ H i ∧ H (i+1) = H i \ C) →
      Within (a j) (H j) A → Ready (a j) (a (j+1)) (H j) (task U Z rank j) c)
    (last : ∀ x, (a S.card).hi x + A ≤ val J x - massRef Z + 5*η*n) :
    Continue U η ∧ Result d η n G S T := by
  obtain ⟨H,h0,live,acts⟩ := StarTrack.path a J (task U Z rank) hc ht budget start step
  have ext (j : S) : ∃ f, (Z j).Fits f ∧
      (j.val ∈ front S n (n/q/d) → (Z j).C f = U.F j) ∧
      (Z j).C f ≤ H (rank j) ∧ H (rank j+1) = H (rank j) \ (Z j).C f := by
    obtain ⟨C,w,v,l⟩ := acts _ (limit j)
    obtain ⟨⟨f,h,e⟩,m⟩ := w j rfl
    exact ⟨f,h,by rwa [e],e.symm ▸ v,by rwa [e]⟩
  choose f w m v l using ext
  let C := fun j => (Z j).C (f j)
  have down (i j : ℕ) (ij : i ≤ j) (hj : j ≤ S.card) : H j ≤ H i := by
    induction j, ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      obtain ⟨C,_,_,e⟩ := acts j hj
      rw [e]
      exact fun _ _ z => ih (by omega) z.1
  refine finish U sub hn tr ep eu big upper Z f w rank one m ?_ ?_
  · intro j x y e
    have h := v j e
    refine ⟨subJ (by rw [← h0];exact down 0 _ (by omega) (limit j).le h),?_⟩
    rw [iSup_adj]
    rintro ⟨⟨i,lt⟩,g⟩
    have u := down (rank i+1) _ lt (limit j).le h
    rw [l i] at u
    exact u.2 g
  intro x
  have eq : massRef Z = average C := by
    rw [massRef,average,mul_sum]
    exact congrArg (· / (n:ℝ)) (sum_congr rfl fun j _ => double _ _ (f j) (w j).1)
  have z := calendarSum H C rank one limit v l x
  rw [h0] at z
  change average C - 5*η*n ≤ ∑ j, ((C j).degree x:ℝ)
  linarith only [eq,z,last x,((live _ le_rfl).1 x).2]
end
end StarBridge
namespace StarBridge
open StarLink StarBud SimpleGraph StarEarly Finset
open scoped Classical
noncomputable section
variable {n d q k : ℕ} {η : ℝ} {S : Finset ℕ} {G : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)} {R : Supply d G S}
open StarTrack StarChoice StarWalk
open StarLedger StarSum StarHost StarFive StarLocal
variable (U : Start d q G S T) (Z : ∀ j, Shape U.R T j)
    (rank : S → ℕ) (one : Function.Injective rank) (j : S)
    (a b : Guide n) (J : SimpleGraph (Fin n)) {c : ℝ}
include one in
theorem readyOf (old : j.val ∉ front S n (n/q/d))
    (p : Law (Fin j → Fin n)) (fit : ∀ f, 0 < p.p f → (Z j).Fits f)
    (st : Step a b J (Z j).C p c) :
    Ready a b J (task U Z rank (rank j)) c := by
  refine ⟨_,inferInstance,_,p,st,?_⟩
  intro v hv l eq
  obtain rfl := one eq
  exact ⟨⟨v,fit v hv,rfl⟩,fun h => (old h).elim⟩
include one in
theorem readyPlain (old : j.val ∉ front S n (n/q/d)) (free : U.R.I j = ∅)
    (tree : (T j).IsTree) (deg : (T j).maxDegree ≤ d) (hd : 1 ≤ d) (jp : 0 < j.val)
    {K R : ℕ} {β γ α g u D : ℝ} (kp : 2 ≤ K)
    (reg : Regime β γ α g u D) (num : Numeric d K R β γ α g 3 n)
    (many : 2880 < exponent g α (width d K)^5*n)
    (high : ∀ x, |frac univ (J.neighborFinset x)-D| ≤ u)
    (co : ∀ x y, 3/2*γ+5*g ≤ frac univ (J.neighborFinset x ∩ J.neighborFinset y))
    (space : α*n ≤ (n:ℝ)-j.val) (cd : (d:ℝ) ≤ c) (cw : 2*d ≤ c*b.w)
    (lo : ∀ x, StarBridge.vol (T j) (Z j).B/n+d*delta g n ≤ a.lo x-b.lo x)
    (hi : ∀ x, a.hi x-b.hi x ≤ StarBridge.vol (T j) (Z j).B/n-d*delta g n)
    (scale : b.w ≤ a.w*(1-2*(StarLedger.tariff d K β γ α g u D n n j.val / (1-1/(4*(n:ℝ)^2)))))
    (paid : ∀ x, (a.h x-b.h x)*b.w ≥ exterior d K g n n j.val) :
    Ready a b J (task U Z rank (rank j)) c := by
  have eq : (Z j).B = univ := by ext; simp [(Z j).cut.core,free]
  have card : (Z j).B.card = j.val := by simp [eq]
  have lk : Linked (T j) (Z j).B := by rw [eq];exact wholeLink tree
  have pos : (Z j).B.Nonempty := card_pos.mp (by rwa [card])
  obtain ⟨p,ok,mean,rows⟩ := StarLedger.ordinary (n := n) (k := j.val) (d := d) (K := K) (R := R) (G := T j) (B := (Z j).B) (I := Empty) (β := β) (γ := γ) (α := α) (g := g) (u := u) (D := D) tree lk pos deg hd kp (fun x => J.neighborFinset x) univ
    (fun _ : Empty => ∅) reg num many (fun x y => (J.mem_neighborFinset x y).trans (Iff.trans (show J.Adj x y ↔ J.Adj y x from J.adj_comm x y) (J.mem_neighborFinset y x).symm))
    high co (by rw [card_univ,Fintype.card_fin,sub_self]; exact mul_nonneg reg.gap.le (Nat.cast_nonneg _))
    (by rw [card_univ,Fintype.card_fin,card];exact space) (by simp)
  apply readyOf U Z rank one j a b J old p
  · exact fun f hf => ⟨(ok f hf).inj,by simp [free],by simp [masks,free]⟩
  constructor
  · rintro f hf x y ⟨_,i,hi,l,hl,e,rfl,rfl⟩
    exact (J.mem_neighborFinset _ _).mp ((ok f hf).edges i hi l hl e)
  · intro f hf x
    have le : val ((Z j).C f) x ≤ d := Nat.cast_le.mpr
      (physicalDegree (T j) (Z j).B f (ok f hf).inj deg x)
    exact ⟨le.trans cd,(mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ) ≤ 2)).trans cw⟩
  · intro x
    have w := abs_le.mp (mean x)
    rw [if_pos (mem_univ _),card_univ,Fintype.card_fin] at w
    constructor
    · refine (hi x).trans ?_
      unfold StarTrack.val Shape.C
      linarith only [w.1]
    · refine le_trans ?_ (lo x)
      unfold StarTrack.val Shape.C
      linarith only [w.2]
  · simp only [card_univ,Fintype.card_fin,card] at rows
    exact ⟨_,fun _ => exterior d K g n n j.val,scale,paid,rows⟩
include one in
theorem readyFixed (old : j.val ∈ front S n (n/q/d)) (sub : U.F j ≤ J)
    (cd : ∀ x, val (U.F j) x ≤ c ∧ 2*val (U.F j) x ≤ c*b.w)
    (pay : ∀ x, a.hi x - b.hi x ≤ val (U.F j) x ∧ val (U.F j) x ≤ a.lo x - b.lo x)
    (scale : b.w ≤ a.w) {r : Fin n → ℝ} (fee : ∀ x, (a.h x-b.h x)*b.w ≥ r x)
    (high : ∀ x, val (U.F j) x ≤ r x) :
    Ready a b J (task U Z rank (rank j)) c := by
  refine ⟨Unit,inferInstance,fun _ => U.F j,pureLaw (),?_,?_⟩
  · refine ⟨fun _ _ => sub,fun _ _ => cd,fun x => by rw [mean_const];exact pay x,
      0,r,by simpa using scale,fee,?_⟩
    intro x Y
    rw [mean_const,mul_zero,zero_add]
    exact le_trans (Nat.cast_le.mpr ((card_le_card inter_subset_left).trans_eq
      (card_neighborFinset_eq_degree _ _))) (high x)
  intro _ _ l eq
  have h := one eq
  subst l
  exact ⟨fixed U j old (Z j),fun _ => rfl⟩
end
end StarBridge
namespace StarBridge
open StarLink StarBud SimpleGraph StarEarly Finset
open scoped Classical
noncomputable section
variable {n d q k : ℕ} {η : ℝ} {S : Finset ℕ} {G : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)} {R : Supply d G S}
open StarTrack StarChoice StarWalk
def forbidden (R : Supply d G S) (j : S) := masks R j ∪ (R.I j).image R.a
theorem Light.forbidden (h : Light R) (x) :
    (univ.filter fun j => x ∈ StarBridge.forbidden R j).card ≤ 96*R.L+3 := by
  let A := (univ.filter fun j => x ∈ masks R j)
  let B := ((range (n-1)).filter fun i => R.a i = x).image R.o
  have u : B.card ≤ 1 := card_image_le.trans (h.pin x)
  refine le_trans (card_le_card (t := A ∪ B) ?_) ((card_union_le _ _).trans ?_)
  · intro j e
    rcases mem_union.mp (mem_filter.mp e).2 with t|t
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,t⟩)
    obtain ⟨i,hi,eq⟩ := mem_image.mp t
    obtain ⟨v,w⟩ := mem_filter.mp hi
    exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨v,eq⟩,w⟩)
  have z : A.card ≤ 96*R.L+2 := h.columns x
  omega
theorem chooseAux (U : Start d q G S T) (qp : 20000 ≤ q) (hn : 6 ≤ n)
    (sub : S ⊆ Icc 2 n) :
    ∃ f : S → Fin n, (∀ j, f j ∉ forbidden U.R j) ∧
      ∀ x, (univ.filter fun j => f j = x).card ≤ 2 := by
  let V := fun j => (univ \ forbidden U.R j) ×ˢ (univ : Finset (Fin 2))
  have cap (j) : S.card ≤ (V j).card := by
    have h := (trims U qp j).2.2
    change 1000*(masks U.R j).card ≤ n at h
    have f : (forbidden U.R j).card ≤ (masks U.R j).card + 2 :=
      (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans (U.few j)) _)
    have l := card_le_card sub
    simp [V,card_sdiff_of_subset (subset_univ _),Nat.card_Icc] at l ⊢
    omega
  have all (D : Finset S) : ∃ f : S → Fin n × Fin 2, Set.InjOn f ↑D ∧ ∀ j ∈ D, f j ∈ V j := by
    induction D using Finset.induction_on with
    | empty => exact ⟨fun _ => (⟨0,by omega⟩,0),by simp,by simp⟩
    | @insert j D out ih =>
      obtain ⟨f,h,t⟩ := ih
      have lt : D.card < S.card := by
        have a := card_le_univ (insert j D)
        rwa [card_insert_of_notMem out,Fintype.card_coe] at a
      obtain ⟨z,hz,fr⟩ := not_subset.mp (show ¬V j ⊆ D.image f from
        fun e => lt.not_ge ((cap j).trans ((card_le_card e).trans card_image_le)))
      let g := Function.update f j z
      have old (i) (hi : i ∈ D) : g i = f i := Function.update_of_ne (show i ≠ j from fun e => out (e ▸ hi)) _ _
      have fresh (i) (hi : i ∈ D) : g i ≠ g j := by
        rw [old i hi,show g j = z from Function.update_self _ _ _]
        exact fun e => fr (mem_image.mpr ⟨i,hi,e⟩)
      refine ⟨g,?_,?_⟩
      · intro x hx y hy eq
        rcases mem_insert.mp hx with rfl|u <;> rcases mem_insert.mp hy with rfl|v
        · rfl
        · exact (fresh _ v eq.symm).elim
        · exact (fresh _ u eq).elim
        exact h u v (by rwa [old x u,old y v] at eq)
      intro i hi
      rcases mem_insert.mp hi with rfl|u
      · simpa [g] using hz
      rw [old i u]
      exact t _ u
  obtain ⟨f,inj,e⟩ := all univ
  refine ⟨fun j => (f j).1,fun j => (mem_sdiff.mp (mem_product.mp (e _ (mem_univ j))).1).2,?_⟩
  intro x
  let D := univ.filter fun j => (f j).1 = x
  have same : Set.InjOn (fun j => (f j).2) ↑D := by
    intro i hi j hj eq
    exact inj (mem_univ _) (mem_univ _) (Prod.ext
      ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) eq)
  change D.card ≤ 2
  rw [← card_image_of_injOn same]
  simpa using card_le_univ (D.image (fun j => (f j).2))
end
end StarBridge
namespace StarBridge
open StarLink StarBud SimpleGraph StarEarly Finset
open scoped Classical
noncomputable section
variable {n d q k : ℕ} {η : ℝ} {S : Finset ℕ} {G : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)} {R : Supply d G S}
open StarTrack StarChoice StarWalk
open StarTwig StarLedger
variable {j : S}
structure Panel (R : Supply d G S) (T : ∀ k, SimpleGraph (Fin k)) (j : S)
    (aux : Fin n) where
  sh : Shape R T j
  A : Finset (Fin j)
  a : Fin j
  v : Fin j
  r : Fin j
  w : Fin j
  z : Fin j
  h : Fin j
  pt : Patch (T j) d sh.B A a v r w z h
  X : Fin n
  Y : Fin n
  hx : X ∉ masks R j
  hy : Y ∉ masks R j
  ne : X ≠ Y
  pins : ∀ f : Fin j → Fin n, f a = X → f w = Y → ∀ i ∈ R.I j, f (sh.a i) = R.a i
  origin : ∀ x, x = X ∨ x = Y → x = aux ∨ x ∈ (R.I j).image R.a
theorem prepare (U : Start d q G S T) (qp : 20000 ≤ q) (j : S)
    (one : (U.R.I j).Nonempty) (tree : (T j).IsTree) (deg : (T j).maxDegree ≤ d)
    (large : (d+1)^7 < j.val) (aux : Fin n) (fr : aux ∉ forbidden U.R j) :
    Nonempty (Panel U.R T j aux) := by
  obtain ⟨a,b,sep,ar,br,_⟩ := both tree deg large
  have cut : Disjoint (StarBud.cut (T j) a.c a.a) (StarBud.cut (T j) b.c b.a) :=
    sep.mono a.sub b.sub
  have left (v) (l : v ∈ a.B) (t : v ∉ StarBud.cut (T j) a.c a.a) :
      v ∈ (univ \ StarBud.cut (T j) a.c a.a) \ StarBud.cut (T j) b.c b.a :=
    mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,t⟩,fun h => disjoint_left.mp sep l (b.sub h)⟩
  have right (v) (l : v ∈ b.B) (t : v ∉ StarBud.cut (T j) b.c b.a) :
      v ∈ (univ \ StarBud.cut (T j) a.c a.a) \ StarBud.cut (T j) b.c b.a :=
    mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun h => disjoint_right.mp sep l (a.sub h)⟩,t⟩
  have p := left _ a.ain a.stay.1
  have r := left _ a.vin a.stay.2
  have s := right _ b.ain b.stay.1
  have t := right _ b.vin b.stay.2
  have first : centerBody a b ⊆ univ \ StarBud.cut (T j) a.c a.a :=
    fun _ h => mem_sdiff.mpr ⟨mem_univ _,fun u => (mem_sdiff.mp (mem_sdiff.mp h).1).2 (a.sub u)⟩
  have extra : aux ∉ masks U.R j := fun h => fr (mem_union_left _ h)
  obtain ⟨inside,diff,_⟩ := trims U qp j
  have ok (i) (hi : i ∈ U.R.I j) : U.R.a i ∉ masks U.R j := (mem_sdiff.mp (inside i hi)).2
  have second := U.few j
  have size := card_pos.mpr one
  rcases (show (U.R.I j).card = 1 ∨ (U.R.I j).card = 2 by omega) with u|u
  · obtain ⟨i,e⟩ := card_eq_one.mp u
    have hi : i ∈ U.R.I j := by simp [e]
    let z : Shape U.R T j := ⟨univ \ StarBud.cut (T j) a.c a.a,fun _ => a.c,fun _ => a.a,
      ⟨fun _ _ => a.bud,fun _ _ => (mem_sdiff.mp p).1,by simp [e],by simp [e]⟩⟩
    have pt := patch tree a b sep ar br (a.bud.remove (wholeLink tree)) first (mem_sdiff.mp p).1
      (mem_sdiff.mp r).1 (mem_sdiff.mp s).1 (mem_sdiff.mp t).1
    refine ⟨⟨z,_,_,_,_,_,_,_,pt,U.R.a i,aux,ok i hi,extra,?_,?_,?_⟩⟩
    · exact fun h => fr (mem_union_right _ (mem_image.mpr ⟨i,hi,h⟩))
    · intro f l _ y hy
      rw [mem_singleton.mp (e ▸ hy : y ∈ ({i} : Finset ℕ))]
      exact l
    rintro x (rfl|rfl)
    · exact Or.inr (mem_image_of_mem _ hi)
    exact Or.inl rfl
  obtain ⟨i,l,il,e⟩ := card_eq_two.mp u
  have hi : i ∈ U.R.I j := by simp [e]
  have hl : l ∈ U.R.I j := by simp [e]
  let c := fun m => if m = i then a.c else b.c
  let o := fun m => if m = i then a.a else b.a
  let D := (univ \ StarBud.cut (T j) a.c a.a) \ StarBud.cut (T j) b.c b.a
  have cr : Carve (T j) D (U.R.I j) c o := by
    rw [e]
    refine ⟨?_,?_,?_,?_⟩
    · simp [c,o,il.symm,a.bud,b.bud]
    · intro m hm
      rcases mem_insert.mp hm with rfl|h
      · simpa only [o,if_pos rfl] using p
      rw [mem_singleton.mp h]
      simpa only [o,if_neg il.symm] using s
    · simp [c,o,il,il.symm,cut,cut.symm]
    simp [c,o,il.symm,D]
  have sub : centerBody a b ⊆ D := fun _ h =>
    mem_sdiff.mpr ⟨first h,fun u => (mem_sdiff.mp h).2 (b.sub u)⟩
  have pt := patch tree a b sep ar br (b.bud.remove (a.bud.remove (wholeLink tree))) sub p r s t
  refine ⟨⟨⟨D,c,o,cr⟩,_,_,_,_,_,_,_,pt,U.R.a i,U.R.a l,ok _ hi,ok _ hl,
    fun h => il (diff hi hl h),?_,?_⟩⟩
  · intro f u v
    change ∀ m ∈ U.R.I j, f (o m) = U.R.a m
    simp [e,o,il.symm,u,v]
  rintro x (rfl|rfl)
  · exact Or.inr (mem_image_of_mem _ hi)
  exact Or.inr (mem_image_of_mem _ hl)
end
end StarBridge
namespace StarBridge
open StarLink StarBud SimpleGraph StarEarly Finset
open scoped Classical
noncomputable section
variable {n d q k : ℕ} {η : ℝ} {S : Finset ℕ} {G : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)} {R : Supply d G S}
open StarTrack StarChoice StarWalk
open StarTwig StarLedger
variable {j : S}
open StarSum StarHost StarLocal
variable {aux : Fin n}
def Panel.W (_ : Panel R T j aux) := univ \ masks R j
def Panel.P (p : Panel R T j aux) := p.W \ {p.X,p.Y}
def Panel.fee (p : Panel R T j aux) (m : ℕ) (g : ℝ) (x : Fin n) :=
  StarTwig.charge d m (p.sh.B \ p.A).card p.X p.Y x p.P.card g n
theorem Panel.small (U : Start d q G S T) (p : Panel U.R T j aux) :
    n ≤ p.P.card + (2*(6*U.R.L+2)+2) := by
  have l : (masks U.R j).card ≤ 2*(6*U.R.L+2) := by
    have e := sum_le_sum (s := U.R.I j) (fun i hi => U.masks i (mem_range.mp (mem_filter.mp hi).1))
    rw [sum_const,smul_eq_mul] at e
    exact card_biUnion_le.trans (e.trans (Nat.mul_le_mul_right _ (U.few j)))
  have w : n ≤ p.W.card + (masks U.R j).card := by
    simpa [Panel.W] using (card_le_card_sdiff_add_card (s := univ) (t := masks U.R j))
  have r : p.W.card ≤ p.P.card + ({p.X,p.Y} : Finset _).card := card_le_card_sdiff_add_card
  have e := card_insert_le p.X ({p.Y} : Finset _)
  rw [card_singleton] at e
  omega
theorem readyOwner (U : Start d q G S T) (Z : ∀ i, Shape U.R T i)
    (rank : S → ℕ) (one : Function.Injective rank) (p : Panel U.R T j aux)
    (same : Z j = p.sh) (old : j.val ∉ front S n (n/q/d))
    (tree : (T j).IsTree) (deg : (T j).maxDegree ≤ d) (hd : 1 ≤ d)
    (a b : Guide n) (J : SimpleGraph (Fin n)) {c : ℝ}
    {K R m : ℕ} {β γ α g u D : ℝ} (kp : 2 ≤ K)
    (reg : Regime β γ α g u D) (num : Numeric d K R β γ α g 3 n)
    (many : 2880 < exponent g α (width d K)^5*n)
    (high : ∀ x, |frac univ (J.neighborFinset x)-D| ≤ u)
    (co : ∀ x y, 3/2*γ+5*g ≤ frac univ (J.neighborFinset x ∩ J.neighborFinset y))
    (exc : (n:ℝ)-p.P.card ≤ g*n) (space : α*n ≤ (p.P.card:ℝ)-p.A.card)
    (mp : 0 < m) (extra : ((p.sh.B \ p.A).card:ℝ)+m ≤ 3/2*γ*(α*n))
    (cd : (d:ℝ) ≤ c) (cw : 2*d ≤ c*b.w)
    (lo : ∀ x, StarTwig.target (T j) p.A p.P x+d*delta g n+p.fee m g x ≤ a.lo x-b.lo x)
    (hi : ∀ x, a.hi x-b.hi x ≤ StarTwig.target (T j) p.A p.P x-d*delta g n)
    (scale : b.w ≤ a.w*(1-2*(StarLedger.tariff d K β γ α g u D n p.P.card p.A.card /
      (1-1/(4*(n:ℝ)^2)))))
    (paid : ∀ x, (a.h x-b.h x)*b.w ≥ exterior d K g n p.P.card p.A.card + p.fee m g x) :
    Ready a b J (task U Z rank (rank j)) c := by
  obtain ⟨l,ok,me,rows⟩ := StarTwig.owner tree p.pt deg hd (fun x => J.neighborFinset x)
    p.W p.P (mem_sdiff.mpr ⟨mem_univ _,p.hx⟩) (mem_sdiff.mpr ⟨mem_univ _,p.hy⟩) p.ne
    sdiff_subset (by simp [Panel.P]) (by simp [Panel.P]) kp reg num many
    (fun x y => by rw [mem_neighborFinset,mem_neighborFinset,J.adj_comm]) high co exc space mp extra
  apply readyOf U Z rank one j a b J old l
  · rw [same]
    intro f hf
    obtain ⟨pg,u,v⟩ := ok f hf
    exact ⟨pg.inj,p.pins f u v,fun i hi => (mem_sdiff.mp (pg.inside i hi)).2⟩
  rw [same]
  refine ⟨?_,?_,?_,_,fun x => exterior d K g n p.P.card p.A.card + p.fee m g x,scale,paid,?_⟩
  · rintro f hf x y ⟨_,i,hi,t,ht,e,rfl,rfl⟩
    exact (J.mem_neighborFinset _ _).mp ((ok f hf).1.edges i hi t ht e)
  · intro f hf x
    have le : val (p.sh.C f) x ≤ d := Nat.cast_le.mpr
      (physicalDegree _ _ _ (ok f hf).1.inj deg x)
    exact ⟨le.trans cd,(mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ) ≤ 2)).trans cw⟩
  · exact fun x => ⟨(hi x).trans (me x).1,(me x).2.trans (lo x)⟩
  intro x F
  rw [← add_assoc]
  exact rows x F
end
end StarBridge
namespace StarGuide
open StarChoice StarTrack Real Finset SimpleGraph StarHost StarLocal
open scoped Classical
noncomputable section
variable {n d : ℕ} {L c A u γ g : ℝ} {J : SimpleGraph (Fin n)}
def scale (L : ℝ) (n i : ℕ) := exp (-L*i/n)
def profile (L D : ℝ) (e : Fin n → ℝ) (i : ℕ) : Guide n where
  lo x := D - e x
  hi x := D + e x
  h x := n/4 - e x/exp (-L)
  w := scale L n i
  pos := exp_pos _
theorem floorWeight (lp : 0 < L) {i : ℕ} (le : i ≤ n) (np : 0 < n) :
    exp (-L) ≤ scale L n i := by
  apply exp_le_exp.mpr
  rw [le_div_iff₀ (by positivity : (0:ℝ) < n)]
  exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr le) (neg_nonpos.mpr lp.le)
theorem discount (i : ℕ) (lp : 0 < L) (large : L ≤ n) {price : ℝ}
    (pr : price ≤ L/(4*n)) :
    scale L n (i+1) ≤ scale L n i * (1-2*price) := by
  have np := lp.trans_le large
  have a : 0 < L/n := div_pos lp np
  have b : L/n ≤ 1 := (div_le_one np).mpr large
  have e : exp (-(L/n)) ≤ 1-L/n/2 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp (L/n))
      (show 0 ≤ 1-L/n/2 by linarith)]
  unfold scale
  rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_div,neg_div,exp_add]
  refine mul_le_mul_of_nonneg_left (e.trans ?_) (exp_pos _).le
  have t : L/(4*n) = L/n/4 := by ring
  linarith
theorem fee (D E : ℝ) (s t : Fin n → ℝ) {i : ℕ} (le : i+1 ≤ n) (lp : 0 < L)
    (x : Fin n) {r : ℝ} (rp : 0 ≤ r) (h : r ≤ t x - s x) :
    r ≤ ((profile L D s i).h x - (profile L E t (i+1)).h x)*(profile L E t (i+1)).w := by
  simp only [profile,sub_sub_sub_cancel_left,← sub_div]
  have e := floorWeight lp le (by omega)
  calc
    _ ≤ t x - s x := h
    _ = (t x - s x) / exp (-L) * exp (-L) := (div_mul_cancel₀ _ (exp_pos _).ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left e (div_nonneg (rp.trans h) (exp_pos _).le)
theorem window (D : ℝ) (s : Fin n → ℝ) (i : ℕ) (le : i ≤ n)
    (lp : 0 < L) (np : 0 < n)
    (ok : Within (profile L D s i) J A)
    (narrow : ∀ x, s x + A ≤ u*n)
    (buffer : ∀ x, s x ≤ exp (-L)*n/16) (az : A ≤ (n:ℝ)/8)
    (room : 3/2*γ+5*g ≤ exp (-L)/4) :
    (∀ x, |frac univ (J.neighborFinset x)-D/n| ≤ u) ∧
    ∀ x y, 3/2*γ+5*g ≤ frac univ (J.neighborFinset x ∩ J.neighborFinset y) := by
  have pos : (0:ℝ) < n := by exact_mod_cast np
  have ratio (F : Finset (Fin n)) : frac univ F = (F.card:ℝ)/n := by
    simp [frac]
  constructor
  · intro x
    rw [ratio,card_neighborFinset_eq_degree,← sub_div,abs_div,abs_of_pos pos,div_le_iff₀ pos]
    have t := ok.1 x
    simp only [profile,StarTrack.val] at t
    exact abs_le.mpr ⟨by linarith [narrow x],by linarith [narrow x]⟩
  intro x y
  rw [ratio,le_div_iff₀ pos]
  have low (x) : s x / exp (-L) ≤ (n:ℝ)/16 := by
    rw [div_le_iff₀ (exp_pos _)]
    linarith [buffer x]
  refine (mul_le_mul_of_nonneg_right room pos.le).trans (le_trans ?_ (ok.2 x y).le)
  rw [show exp (-L)/4*n = (n:ℝ)/4*exp (-L) by ring]
  apply mul_le_mul _ (floorWeight lp le np) (exp_pos _).le
  · simp only [profile]
    linarith [low x,low y]
  simp only [profile]
  linarith [low x,low y]
theorem priceRange (lp : 0 < L) {i : ℕ} (le : i ≤ n) (np : 0 < n)
    (cd : 2*d/exp (-L) ≤ c) :
    (d:ℝ) ≤ c ∧ 2*d ≤ c*scale L n i := by
  have f := (div_le_iff₀ (exp_pos _)).mp cd
  have u : 0 ≤ c := le_trans (by positivity) cd
  have z := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (neg_nonpos.mpr lp.le)) u
  exact ⟨by linarith, f.trans (mul_le_mul_of_nonneg_left (floorWeight lp le np) u)⟩
end
end StarGuide
namespace StarGuide
open StarChoice StarTrack Real Finset SimpleGraph StarHost StarLocal
open scoped Classical
noncomputable section
variable {n d : ℕ} {L c A u γ g : ℝ} {J : SimpleGraph (Fin n)}
open StarSum StarFair StarDebit
variable {K : ℕ} {β α D η M m N : ℝ}
def speed (η : ℝ) := 160 * exp 1 / η
theorem penalty (reg : Regime β γ α g u D) (up : 0 ≤ u) (cover : γ ≤ D) :
    0 ≤ errRate (u+5*g) β γ D ∧ errRate (u+5*g) β γ D ≤ 1 := by
  have gp := reg.gp
  have bp := reg.bp
  have dp := gp.trans_le cover
  have gap := reg.gap
  have f := (div_le_iff₀ bp).mp (show 2*(u+5*g)/β ≤ γ/8 by linarith [reg.flat])
  unfold errRate
  refine ⟨by positivity,?_⟩
  have e : 8*(u+5*g)/(β*γ) ≤ 1/2 := by rw [div_le_iff₀ (by positivity)];linarith
  have t : (u+5*g)/(D*β) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right cover bp.le]
  linarith
theorem price (reg : Regime β γ α g u D) (up : 0 ≤ u) (cover : γ ≤ D)
    (ep : 0 < η) (eu : η ≤ 1) (de : η ≤ D)
    (np : 1 ≤ N) (ml : N/2 ≤ M) (mu : M ≤ N) (mp : 0 ≤ m) (mn : m ≤ N)
    (risk : StarFair.scale β ≤ (M-1)/2) (ch : width d K ≤ α*N)
    (tiny : g ≤ 1/32) (cost : 6*d*StarFair.scale β*g ≤ 1) :
    StarLedger.tariff d K β γ α g u D N M m / (1-1/(4*N^2)) ≤ speed η/(4*N) := by
  have bp := reg.bp
  have gap := reg.gap
  have dp := ep.trans_le de
  have ap := reg.ap
  have sp : 0 < StarFair.scale β := by unfold StarFair.scale;positivity
  have big : 0 < M-1 := by linarith
  have pp : 0 < M := by linarith
  have nn : 0 < N := by linarith
  have q : StarFair.scale β/(M-1) ≤ 1/2 := by rw [div_le_iff₀ big];linarith
  have r : (StarFair.scale β/(M-1))^2 ≤ 1/4 := by
    nlinarith [div_pos sp big]
  have sz : width d K/(α*N) ≤ 1 := (div_le_one (by positivity)).mpr ch
  have ex : (StarFair.scale β/(M-1))^2 + 4*(1+width d K/(α*N))*(3*g) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right sz gap.le]
  have s : 2*d*StarFair.scale β*M*(3*g) ≤ N := by
    linarith [mul_le_mul_of_nonneg_right cost pp.le]
  obtain ⟨rp,ru⟩ := penalty reg up cover
  have t : 2*m*errRate (u+5*g) β γ D ≤ 2*N := by
    linarith [mul_le_mul_of_nonneg_left ru mp]
  have z : 2*m/D ≤ 2*N/η := div_le_div₀ (by positivity) (by linarith) ep de
  have a : N ≤ N/η := by rw [le_div_iff₀ ep]; nlinarith
  have b : 2*m/D+(2*d*StarFair.scale β*M*(3*g)+2*m*errRate (u+5*g) β γ D) ≤ 5*N/η := by
    rw [mul_div_assoc 2 N] at z
    rw [mul_div_assoc 5 N]
    linarith only [a,z,s,t]
  have v : (1:ℝ)/2 ≤ 1-1/(4*N^2) := by
    have t : 1/(4*N^2) ≤ 1/2 := by rw [div_le_iff₀ (by positivity)];nlinarith
    linarith
  unfold StarLedger.tariff
  have e : exp 1 * (5*N/η) / (N/2)^2 / (1/2) = speed η / (4*N) := by
    unfold speed
    field_simp
    ring
  rw [← e]
  exact div_le_div₀ (by positivity) (div_le_div₀ (by positivity) (mul_le_mul
    (exp_le_exp.mpr ex) b (by positivity) (exp_pos _).le)
    (by positivity) (pow_le_pow_left₀ (by positivity) ml _)) (by norm_num) v
theorem simultaneous (n r : ℕ) (np : 0 < n) (le : r ≤ n) (cp : 0 < c) (ap : 0 < A)
    (tail : (2*(n:ℝ)+n^2)*exp (-(A^2)/(2*n*c^2)) < 1) :
    Safe (Test n) r c (A/(n*c^2)) A := by
  have h : Safe (Test n) n c (A/(n*c^2)) A := by
    apply StarChoice.azuma cp ap np
    simpa [Test,Fintype.card_sum,Fintype.card_prod,two_mul,pow_two] using tail
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (by positivity))) (Nat.cast_nonneg _)) h
end
end StarGuide
namespace StarBridge
open StarLink StarBud SimpleGraph StarEarly Finset
open scoped Classical
noncomputable section
variable {n d q k : ℕ} {η : ℝ} {S : Finset ℕ} {G : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)} {R : Supply d G S}
open StarTrack StarChoice StarWalk
open StarTwig StarLedger
variable {j : S}
def block (R : Supply d G S) (aux : S → Fin n) (j : S) :=
  insert (aux j) (forbidden R j)
def active (R : Supply d G S) (aux : S → Fin n) (j : S) :=
  insert (aux j) ((R.I j).image R.a)
theorem aggregate (U : Start d q G S T) (light : Light U.R) (qp : 20000 ≤ q)
    (hn : 6 ≤ n) (sub : S ⊆ Icc 2 n) :
    ∃ aux : S → Fin n, (∀ j, aux j ∉ forbidden U.R j) ∧
      (∀ x, (univ.filter fun j => x ∈ block U.R aux j).card ≤ 96*U.R.L+5) ∧
      ∀ x, (univ.filter fun j => x ∈ active U.R aux j).card ≤ 3 := by
  obtain ⟨f,ok,u⟩ := chooseAux U qp hn sub
  have cnt (A : S → Finset (Fin n)) (x) :
      (univ.filter fun j => x ∈ insert (f j) (A j)).card ≤
        2 + (univ.filter fun j => x ∈ A j).card := by
    refine le_trans (card_le_card ?_) ((card_union_le _ _).trans (Nat.add_le_add (u x) le_rfl))
    intro j hj
    simp only [mem_filter,mem_insert,mem_univ,true_and,mem_union] at hj ⊢
    exact hj.imp Eq.symm id
  refine ⟨f,ok,fun x => (cnt (forbidden U.R) x).trans (by have := light.forbidden x;omega),?_⟩
  intro x
  refine (cnt (fun j => (U.R.I j).image U.R.a) x).trans (Nat.add_le_add_left (show _ ≤ 1 from ?_) 2)
  refine le_trans (card_le_card ?_) ((card_image_le (f := U.R.o)).trans (light.pin x))
  intro j hj
  obtain ⟨i,hi,e⟩ := mem_image.mp (mem_filter.mp hj).2
  obtain ⟨a,b⟩ := mem_filter.mp hi
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨a,e⟩,b⟩
theorem Panel.included {aux : S → Fin n} (p : Panel R T j (aux j)) (x) :
    (x ∉ p.P → x ∈ block R aux j) ∧ (x = p.X ∨ x = p.Y → x ∈ active R aux j) := by
  have hit (h : x = p.X ∨ x = p.Y) : x ∈ active R aux j := mem_insert.mpr (p.origin x h)
  refine ⟨?_,hit⟩
  intro h
  by_cases m : x ∈ masks R j
  · exact mem_insert_of_mem (mem_union_left _ m)
  have o : x = p.X ∨ x = p.Y := by
    by_contra ne
    exact h (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,m⟩,by simpa using ne⟩)
  exact mem_insert.mpr ((p.origin x o).imp_right (fun t => mem_union_right _ t))
end
end StarBridge
namespace StarBridge
open StarLink StarBud SimpleGraph StarEarly Finset
open scoped Classical
noncomputable section
variable {n d q k : ℕ} {η : ℝ} {S : Finset ℕ} {G : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)} {R : Supply d G S}
open StarTrack StarChoice StarWalk
open StarTwig StarLedger
variable {j : S}
def incidence (F : SimpleGraph (Fin k)) (A B : Finset (Fin k)) := ∑ i ∈ A, wt F B i
theorem turn (F : SimpleGraph (Fin k)) (A B : Finset (Fin k)) :
    incidence F A B = incidence F B A := by
  have id (X Y : Finset (Fin k)) : incidence F X Y =
      ∑ i ∈ X, ∑ j ∈ Y, if F.Adj i j then (1:ℝ) else 0 := by
    apply sum_congr rfl
    intro i _
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,wt]
    congr 2
    ext
    simp
  rw [id,id,sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [F.adj_comm i j]
theorem volumeLoss (F : SimpleGraph (Fin k)) {A B : Finset (Fin k)}
    (sub : A ⊆ B) (deg : F.maxDegree ≤ d) :
    StarBridge.vol F A ≤ StarBridge.vol F B ∧
    StarBridge.vol F B ≤ StarBridge.vol F A + 2*(d:ℝ)*(B \ A).card := by
  have e (S) : incidence F B S = incidence F (B \ A) S + incidence F A S :=
    (sum_sdiff sub).symm
  have cap (S) : 0 ≤ incidence F (B \ A) S ∧ incidence F (B \ A) S ≤ (B \ A).card*(d:ℝ) := by
    refine ⟨sum_nonneg fun i _ => (wtBound F S deg i).1,?_⟩
    simpa [incidence] using (sum_le_sum (s := B \ A) fun i _ => (wtBound F S deg i).2)
  change incidence F A A ≤ incidence F B B ∧ incidence F B B ≤ incidence F A A + _
  rw [e B,turn F A B,e A]
  constructor <;> linarith only [(cap A).1,(cap A).2,(cap B).1,(cap B).2]
theorem bias (F : SimpleGraph (Fin k)) {A B : Finset (Fin k)}
    (sub : A ⊆ B) (deg : F.maxDegree ≤ d) (P : Finset (Fin n))
    (room : A.card < P.card) (x : Fin n) :
    |StarTwig.target F A P x - StarBridge.vol F B/n| ≤
      ((d:ℝ)*((n:ℝ)-P.card)+2*(d:ℝ)*(B \ A).card)/n + (if x ∈ P then 0 else (d:ℝ)) := by
  have le : P.card ≤ n := by simpa using card_le_univ P
  have mp : (0:ℝ) < P.card := by exact_mod_cast Nat.zero_lt_of_lt room
  have mn : (P.card:ℝ) ≤ n := Nat.cast_le.mpr le
  have np := mp.trans_le mn
  have h := volumeLoss F sub deg
  have u := loadBounds F A deg
  have e : StarBridge.vol F A ≤ P.card*(d:ℝ) :=
    u.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr room.le) (Nat.cast_nonneg _))
  have t : 0 ≤ (d:ℝ)*((n:ℝ)-P.card) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr mn)
  unfold StarTwig.target
  split
  · rw [add_zero,abs_le]
    have l := div_le_div_of_nonneg_left u.1 mp mn
    have r : StarBridge.vol F A/P.card - StarBridge.vol F A/n ≤ (d:ℝ)*(n-P.card)/n := by
      rw [div_sub_div _ _ mp.ne' np.ne',div_le_div_iff₀ (by positivity) np]
      have w := mul_le_mul_of_nonneg_right e (sub_nonneg.mpr mn)
      linarith only [mul_le_mul_of_nonneg_right w np.le]
    have p : StarBridge.vol F B/n ≤ StarBridge.vol F A/n + 2*(d:ℝ)*(B \ A).card/n := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right h.2 np.le
    rw [add_div]
    constructor <;> linarith only [l,r,p,div_le_div_of_nonneg_right h.1 np.le,div_nonneg t np.le,
      show 0 ≤ 2*(d:ℝ)*(B \ A).card/n by positivity]
  rw [zero_sub,abs_neg,abs_of_nonneg (div_nonneg (u.1.trans h.1) np.le),div_le_iff₀ np,add_mul,
    div_mul_cancel₀ _ np.ne']
  linarith only [e,h.2,t]
end
end StarBridge
namespace StarFinal
open StarLink StarBridge StarGuide StarTrack StarChoice StarBud StarEarly StarSum StarLocal
open StarHost StarTwig Finset SimpleGraph Real
open scoped Classical
noncomputable section
variable {n d k q K R m : ℕ} {η γ g α D : ℝ} {S : Finset ℕ} {G J : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)}
def pace (η : ℝ) := speed (η/2)
def σ (η : ℝ) := exp (-(pace η))
def amp (d : ℕ) (η : ℝ) := 2*(d:ℝ)/σ η
def band (d : ℕ) (g : ℝ) := (35*d+2)*g
def limbs (d : ℕ) := 2*(d+1)^3
structure Constants (d : ℕ) (η : ℝ) where
  q : ℕ
  K : ℕ
  R : ℕ
  m : ℕ
  γ : ℝ
  α : ℝ
  g : ℝ
  hd : 3 ≤ d
  ep : 0 < η
  eu : η ≤ 1/1000
  gp : 0 < g
  ap : 0 < α
  tiny : g ≤ 1/32
  gap : 0 < γ
  room : 3/2*γ+5*g ≤ σ η/4
  cover : γ ≤ η/2
  bound : band d g ≤ σ η/16
  err : band d g+5*g ≤ η/4
  fine : 16*(band d g+5*g) ≤ (η/4)*γ
  cost : 6*d*StarFair.scale (η/4)*g ≤ 1
  qp : 20000 ≤ q
  much : 100 ≤ g*q
  asmall : α*(q:ℝ)*d ≤ 1/2
  kp : 2 ≤ K
  kp' : 1 ≤ g*K
  mp : 0 < m
  low : (limbs d:ℝ) ≤ g*m
variable (b : Constants d η)
structure Enough (b : Constants d η) (n : ℕ) : Prop where
  np : 6 ≤ n
  hn : threshold d b.q ≤ n
  height : (d+1)^7 < n/32
  fixedCost : 1+2*(d+2:ℝ) ≤ η*n
  big : 100 ≤ η*n
  floor : 2*(b.q*d) ≤ n
  ample : 100 ≤ b.g*n
  near : (limbs d:ℝ) ≤ b.g*n
  extra : (limbs d:ℝ)+b.m ≤ 3/2*b.γ*(b.α*n)
  risk : StarFair.scale (η/4) ≤ ((n:ℝ)/2-1)/2
  widthCap : width d b.K ≤ b.α*n
  expCap : pace η ≤ n
  num : Numeric d b.K b.R (η/4) b.γ b.α b.g 3 n
  many : 2880 < exponent b.g b.α (width d b.K)^5*n
  tail : (2*(n:ℝ)+n^2)*exp (-((b.g*n)^2)/(2*n*(amp d η)^2)) < 1
theorem sp (η) : 0 < σ η := exp_pos _
theorem pacePos (ep : 0 < η) : 0 < pace η := by unfold pace speed;positivity
theorem bpos (d : ℕ) (gp : 0 < g) : 0 ≤ band d g := by unfold band;positivity
theorem dp (hd : 3 ≤ d) : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
theorem ampPos (d : ℕ) (hd : 3 ≤ d) (η : ℝ) : 0 < amp d η := by
  have := sp η
  have := dp hd
  unfold amp
  positivity
theorem Constants.reg (low : η/2 ≤ D) (b : Constants d η) :
    Regime (η/4) b.γ b.α b.g (band d b.g) D := by
  have e := b.ep
  refine ⟨by positivity,b.gap,by linarith [b.cover,b.eu],b.ap,b.gp,by linarith [b.err],?_⟩
  have h := b.fine
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith
theorem Enough.price {b : Constants d η} (w : Enough b n)
    (low : η/2 ≤ D) {M l : ℝ} (ml : (n:ℝ)/2 ≤ M) (mu : M ≤ n)
    (lp : 0 ≤ l) (ln : l ≤ n) :
    StarLedger.tariff d b.K (η/4) b.γ b.α b.g (band d b.g) D n M l /
      (1-1/(4*(n:ℝ)^2)) ≤ pace η/(4*n) :=
  StarGuide.price (b.reg low) (bpos _ b.gp) (b.cover.trans low) (by linarith [b.ep])
    (by linarith [b.eu]) low (by exact_mod_cast (show 1 ≤ n by have := w.np;omega))
    ml mu lp ln (by linarith [w.risk]) w.widthCap b.tiny b.cost
theorem growth {z : ℝ} (gp : 0 < g) (zp : 0 < z) (hn : 1 ≤ (n:ℝ))
    (room : 18 < (g^2/(2*z^2))^3 * n) :
    (2*(n:ℝ)+n^2)*exp (-((g*n)^2)/(2*n*z^2)) < 1 := by
  let x := g^2/(2*z^2)
  have np : (0:ℝ) < n := by linarith
  have xp : 0 < x := by unfold x;positivity
  have a := Real.pow_div_factorial_le_exp (x*n) (by positivity) 3
  norm_num [Nat.factorial] at a
  rw [neg_div,show (g*n)^2/(2*n*z^2) = x*n by unfold x;field_simp,
    Real.exp_neg,← div_eq_mul_inv,div_lt_one (exp_pos _)]
  change 18 < x^3 * n at room
  linarith only [a,mul_lt_mul_of_pos_right room (pow_pos np 2),
    show 2*(n:ℝ)+n^2 ≤ 3*(n:ℝ)^2 by nlinarith]
end
end StarFinal
namespace StarSum
open Finset StarFair StarClock StarState StarLocal StarFive StarConvert
open scoped Classical
noncomputable section
variable {H I : Type} [Fintype H] {k l d K R q : ℕ} {p : ℕ → ℕ} {f : ℕ → Fin k}
theorem manyWide (d : ℕ) (β γ α g C : ℝ) (bp : 0 < β) (gp : 0 < γ) (_gu : γ ≤ 1)
    (ap : 0 < α) (p : 0 < g) :
    ∃ K R N : ℕ, 2 ≤ K ∧ 1 ≤ g*K ∧ ∀ n : ℕ, N ≤ n → Numeric d K R β γ α g C n ∧ 2880 < exponent g α (width d K)^5*n := by
  let A := scale β
  have a : 0 < A := by unfold A scale;positivity
  obtain ⟨R,r⟩ := exists_pow_lt_of_lt_one (show 0 < g/(A/α) by positivity)
    (show 1-γ/4 < 1 by linarith)
  let P := (d+1:ℝ)^(2*R)
  obtain ⟨K,hk⟩ := exists_nat_gt (max (max 1 (1/g)) ((A/α)*P/g))
  obtain ⟨k0,k⟩ := max_lt_iff.mp hk
  obtain ⟨kp1,big⟩ := max_lt_iff.mp k0
  have wide : 1 ≤ g*K := by rw [mul_comm];exact ((div_lt_iff₀ p).mp big).le
  have kp : 0 < (K:ℝ) := lt_trans (by unfold P;positivity) k
  let h := width d K
  have hp : 0 < h := by unfold h width;positivity
  have e : 0 < exponent g α h := by unfold exponent;positivity
  obtain ⟨N,z⟩ := exists_nat_gt (max (max (max (4/α) (2/(γ*α))) (h^2*A/α))
    (max ((A^2*h^2/g)/α^2) (12*C/exponent g α h^3)))
  obtain ⟨M,rM⟩ := exists_nat_gt (2880/exponent g α h^5)
  have high : (1:ℕ) < K := by exact_mod_cast kp1
  refine ⟨K,R,max M N,high,wide,fun n hn => ⟨?_,?_⟩⟩
  case refine_2 =>
    have v := (div_lt_iff₀ (pow_pos e 5)).mp (rM.trans_le (show (M:ℝ) ≤ n by exact_mod_cast (le_max_left _ _).trans hn))
    rwa [mul_comm] at v
  have hn : N ≤ n := (le_max_right _ _).trans hn
  obtain ⟨u,v⟩ := max_lt_iff.mp (z.trans_le (show (N:ℝ) ≤ n by exact_mod_cast hn))
  obtain ⟨x,y⟩ := max_lt_iff.mp u
  obtain ⟨x,rr⟩ := max_lt_iff.mp x
  obtain ⟨i,j⟩ := max_lt_iff.mp v
  have np := lt_trans (by positivity : 0 < 4/α) x
  refine ⟨by exact_mod_cast kp,by rw [mul_comm];exact ((div_lt_iff₀ ap).mp x).le,
    by rw [← mul_assoc,mul_comm _ (n:ℝ)];exact ((div_lt_iff₀ (mul_pos gp ap)).mp rr).le,
    by rw [mul_comm α];exact ((div_lt_iff₀ ap).mp y).le,?_,
    by rw [mul_comm _ (n:ℝ)];exact (div_lt_iff₀ (pow_pos e _)).mp j⟩
  have u₁ : A^2*h^2/(α^2*n) < g := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [((div_lt_iff₀ p).mp ((div_lt_iff₀ (pow_pos ap 2)).mp i))]
  have u₂ : A/α*(1-γ/4)^R < g := by rw [mul_comm];exact (lt_div_iff₀ (by positivity)).mp r
  have u₃ : A/α*(P/K) < g := by
    rw [← mul_div_assoc,div_lt_iff₀ kp,mul_comm g]
    exact (div_lt_iff₀ p).mp k
  change A^2*h^2/(α^2*n) + A/α*((1-γ/4)^R + P/K) ≤ 3*g
  linarith only [u₁,u₂,u₃]
end
end StarSum
namespace StarFinal
open StarLink StarBridge StarGuide StarTrack StarChoice StarBud StarEarly StarSum StarLocal
open StarHost StarTwig Finset SimpleGraph Real
open scoped Classical
noncomputable section
variable {n d k q K R m : ℕ} {η γ g α D : ℝ} {S : Finset ℕ} {G J : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)}
open Filter
theorem large (r t : ℝ) (rp : 0 < r) : ∀ᶠ n : ℕ in atTop, t < r*n := by
  obtain ⟨N,h⟩ := exists_nat_gt (t/r)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [mul_comm]
  exact (div_lt_iff₀ rp).mp (h.trans_le (Nat.cast_le.mpr hn))
theorem asymptotic (hd : 3 ≤ d) (ep : 0 < η) (eu : η ≤ 1/1000) :
    ∃ b : Constants d η, ∃ N : ℕ, ∀ n ≥ N, Enough b n := by
  have e := sp η
  let γ := min (η/2) (σ η/16)
  have cp : 0 < γ := by unfold γ;positivity
  have ce : γ ≤ η/2 := min_le_left _ _
  have cs : γ ≤ σ η/16 := min_le_right _ _
  let B := (35*d+7:ℝ)
  let C := 6*(d:ℝ)*StarFair.scale (η/4)
  have p : 0 < B := by unfold B;positivity
  have l := dp hd
  have u : 0 < C := by unfold C StarFair.scale;positivity
  let g := min (min (1/32) (1/C)) (min (σ η/16/B) (min (η/4/B) ((η/4)*γ/16/B)))
  have gp : 0 < g := by unfold g;positivity
  obtain ⟨lt1,lt2⟩ := le_min_iff.mp (le_rfl : g ≤ min (min (1/32) (1/C))
    (min (σ η/16/B) (min (η/4/B) ((η/4)*γ/16/B))))
  obtain ⟨t1,t2⟩ := le_min_iff.mp lt1
  obtain ⟨t3,t4⟩ := le_min_iff.mp lt2
  obtain ⟨t4,t5⟩ := le_min_iff.mp t4
  have byS := (le_div_iff₀ p).mp t3
  have byE := (le_div_iff₀ p).mp t4
  have byG := (le_div_iff₀ p).mp t5
  have roll : g*B = band d g + 5*g := by unfold band B;ring
  rw [roll] at byS byE byG
  obtain ⟨q,hq⟩ := exists_nat_gt (max 20000 (100/g))
  obtain ⟨oq,qq⟩ := max_lt_iff.mp hq
  have qp : 20000 ≤ q := by exact_mod_cast oq.le
  have qo : (0:ℝ) < q := by linarith
  let α := 1/(2*(q:ℝ)*d)
  have ap : 0 < α := by unfold α;positivity
  obtain ⟨K,R,N,kp,kw,many⟩ := StarSum.manyWide d (η/4) γ α g 3 (by positivity)
    cp (by linarith) ap gp
  obtain ⟨m,h⟩ := exists_nat_gt (max 0 ((limbs d:ℝ)/g))
  obtain ⟨mp,mw⟩ := max_lt_iff.mp h
  have small : α*q*d ≤ 1/2 := by
    unfold α
    have pd : 0 < (d:ℝ) := by linarith
    apply le_of_eq;field_simp
  let b : Constants d η := ⟨q,K,R,m,γ,α,g,hd,ep,eu,gp,ap,t1,cp,
    by linarith [bpos d gp],ce,by linarith,byE,by linarith,
    by rw [mul_comm];exact (le_div_iff₀ u).mp t2,qp,
    by rw [mul_comm];exact ((div_lt_iff₀ gp).mp qq).le,small,kp,kw,by exact_mod_cast mp,
    by rw [mul_comm];exact ((div_lt_iff₀ gp).mp mw).le⟩
  have z := ampPos d hd η
  refine ⟨b,eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 6,eventually_ge_atTop (threshold d q),
    eventually_ge_atTop (32*((d+1)^7+1)),eventually_ge_atTop (2*(q*d)),
    large η (1+2*(d+2:ℝ)) ep,large η 100 ep,large g 100 gp,large g (limbs d) gp,
    large (3/2*γ*α) ((limbs d:ℝ)+m) (by positivity),
    large (1/2) (2*StarFair.scale (η/4)+1) (by norm_num),
    large α (width d K) ap,large 1 (pace η) one_pos,
    large ((g^2/(2*(amp d η)^2))^3) 18 (by positivity)] with n nn np hn ht hf
      fx be ag ng ext risk w cap tail
  exact ⟨np,hn,by omega,fx.le,be.le,hf,ag.le,ng.le,by change _ ≤ 3/2*γ*(α*n);rw [← mul_assoc];exact ext.le,
    by linarith only [risk],w.le,by linarith only [cap],(many n nn).1,(many n nn).2,
    growth gp z (by exact_mod_cast (show 1 ≤ n by omega)) tail⟩
end
end StarFinal
namespace StarFinal
open StarLink StarBridge StarGuide StarTrack StarChoice StarBud StarEarly StarSum StarLocal
open StarHost StarTwig Finset SimpleGraph Real
open scoped Classical
noncomputable section
variable {n d k q K R m : ℕ} {η γ g α D : ℝ} {S : Finset ℕ} {G J : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)}
variable {b : Constants d η} (w : Enough b n) (U : Start d b.q G S T)
    (sub : S ⊆ Icc 2 n) (tr : ∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d)
def largeSet (S : Finset ℕ) (n : ℕ) (b : Constants d η) := front S n (n/b.q/d)
def origin (S : Finset ℕ) (η : ℝ) (n : ℕ) : ℝ := StarInitial.target n η (deficit S n)
theorem qsmall (b : Constants d η) (n : ℕ) :
    ((n/b.q:ℕ):ℝ) ≤ b.g*n/100 := by
  have qp : 0 < (b.q:ℝ) := by exact_mod_cast (show 0 < b.q by have := b.qp;omega)
  have h : (b.q:ℝ)*↑(n/b.q:ℕ) ≤ n := by exact_mod_cast Nat.mul_div_le n b.q
  linarith only [mul_le_mul_of_nonneg_right b.much (Nat.cast_nonneg (n/b.q) (α := ℝ)),
    mul_le_mul_of_nonneg_left h b.gp.le]
theorem gSmall (b : Constants d η) : b.g ≤ η/20 := by
  linarith [bpos d b.gp,b.err]
include w in
theorem seed (pu : deficit S n ≤ 1/10)
    (reg : ∀ x, |(G.degree x:ℝ) - (1-deficit S n+3/2*η)*n| ≤ η^2*n) :
    ∃ J : SimpleGraph (Fin n), J ≤ G \ U.R.D ∧
      (∀ i ∈ largeSet S n b, U.F i ≤ J) ∧
      (∀ x, origin S η n ≤ StarTrack.val J x ∧ StarTrack.val J x ≤ origin S η n+b.g*n) ∧
      ∀ x y, (n:ℝ)/2 ≤ joint J x y := by
  let A := fun x => G.neighborFinset x \ U.R.D.neighborFinset x
  have iff (x y) : y ∈ A x ↔ (G \ U.R.D).Adj x y := by simp [A]
  have loss (x) : (A x).card ≤ G.degree x ∧ (G.degree x:ℝ)-(A x).card ≤ η*n/8 := by
    refine ⟨(card_le_card sdiff_subset).trans_eq (card_neighborFinset_eq_degree G x),?_⟩
    have e : (G.neighborFinset x).card ≤ (A x).card+(U.R.D.neighborFinset x).card :=
      card_le_card_sdiff_add_card
    rw [card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at e
    have v : (G.degree x:ℝ) ≤ (A x).card+(U.R.D.degree x:ℝ) := by exact_mod_cast e
    have p : U.R.D.degree x ≤ n/b.q := (Nat.le_div_iff_mul_le (by have := b.qp;omega)).mpr
      (by rw [mul_comm];exact U.small x)
    linarith only [v,(Nat.cast_le (α := ℝ)).mpr p,qsmall b n,
      mul_le_mul_of_nonneg_right (gSmall b) (Nat.cast_nonneg n),mul_pos b.ep
        (show (0:ℝ) < n by exact_mod_cast (show 0 < n by have := w.np; omega))]
  obtain ⟨H,s,h,v,_,co⟩ := StarInitial.make G A (fun x y => by rw [iff,iff,SimpleGraph.adj_comm])
    (fun x e => ((iff _ _).mp e).ne rfl) η (deficit S n) b.ep b.eu pu w.big reg loss
  let C : SimpleGraph (Fin n) := SimpleGraph.mk (fun x y => y ∈ H x)
    (by constructor;intro x y e;exact (s x y).mp e)
    (by constructor;intro x e;exact ((iff _ _).mp (h x e)).ne rfl)
  let B := largeSet S n b
  obtain ⟨J,eJ⟩ : ∃ J : SimpleGraph (Fin n), J = C ⊔ (⨆ i : B, U.F i) := ⟨_,rfl⟩
  have L (j) (hj : j ∈ B) : U.F j ≤ J :=
    by rw [eJ];exact le_trans (le_iSup (fun i : B => U.F i) ⟨j,hj⟩) le_sup_right
  have low (x) : H x ⊆ J.neighborFinset x := fun y hy =>
    (J.mem_neighborFinset _ _).mpr ((show C ≤ J from by rw [eJ];exact le_sup_left) hy)
  refine ⟨J,by rw [eJ];exact sup_le (fun x y e => (iff _ _).mp (h _ e)) (iSup_le fun i => (U.pre _ i.property).2),
    L,?_,?_⟩
  · intro x
    have up : J.neighborFinset x ⊆ H x ∪ B.biUnion (fun i => line (U.F i) x) := by
      intro y e
      have u := (J.mem_neighborFinset _ _).mp e
      rw [eJ] at u
      rw [sup_adj,iSup_adj] at u
      rcases u with t|⟨i,t⟩
      · exact mem_union_left _ t
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,i.property,line_iff.mpr t⟩)
    have hi := (card_le_card up).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl (U.cost x)))
    have lo := card_le_card (low x)
    rw [card_neighborFinset_eq_degree,v] at lo hi
    unfold StarTrack.val origin
    refine ⟨Nat.cast_le.mpr lo,?_⟩
    have u : (J.degree x:ℝ) ≤ (StarInitial.target n η (deficit S n):ℝ) + ↑(n/b.q:ℕ) := by exact_mod_cast hi
    linarith [qsmall b n,mul_nonneg b.gp.le (Nat.cast_nonneg n)]
  intro x y
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := w.np; omega)
  have p := (le_div_iff₀ np).mp (co x y)
  refine le_trans (b := ((H x ∩ H y).card:ℝ)) (by linarith) ?_
  exact Nat.cast_le.mpr (card_le_card (inter_subset_inter (low x) (low y)))
end
end StarFinal
namespace StarFinal
open StarLink StarBridge StarGuide StarTrack StarChoice StarBud StarEarly StarSum StarLocal
open StarHost StarTwig Finset SimpleGraph Real
open scoped Classical
noncomputable section
variable {n d k q K R m : ℕ} {η γ g α D : ℝ} {S : Finset ℕ} {G J : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)}
variable {b : Constants d η} (w : Enough b n) (U : Start d b.q G S T)
    (sub : S ⊆ Icc 2 n) (tr : ∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d)
def rank (j : S) := (univ.filter fun i : S => j.val < i.val).card
def done (S : Finset ℕ) (t : ℕ) := univ.filter fun i : S => rank i < t
theorem before {i j : S} (h : i.val > j.val) : rank i < rank j := by
  unfold rank
  apply card_lt_card
  refine ⟨fun l hl => mem_filter.mpr ⟨mem_univ _,h.trans (mem_filter.mp hl).2⟩,?_⟩
  exact fun t => lt_irrefl _ (mem_filter.mp (t (mem_filter.mpr ⟨mem_univ i,h⟩))).2
theorem once (S : Finset ℕ) : Function.Injective (rank (S := S)) := by
  intro i j h
  rcases lt_trichotomy i.val j.val with l|l|l
  · exact ((before l).ne h.symm).elim
  · exact Subtype.ext l
  exact ((before l).ne h).elim
theorem limit (j : S) : rank j < S.card := by
  have h : (univ.filter fun i : S => j.val < i.val) ⊂ univ :=
    ⟨subset_univ _,fun t => lt_irrefl _ (mem_filter.mp (t (mem_univ j))).2⟩
  simpa [rank] using card_lt_card h
theorem atTime {i : ℕ} (hi : i < S.card) : ∃ j : S, rank j = i := by
  have eq : (univ : Finset S).image rank = range S.card := eq_of_subset_of_card_le
    (image_subset_iff.mpr (fun j _ => mem_range.mpr (limit j)))
    (by simp [card_image_of_injective _ (once S)])
  obtain ⟨j,_,h⟩ := mem_image.mp (eq.symm ▸ mem_range.mpr hi : i ∈ (univ : Finset S).image rank)
  exact ⟨j,h⟩
theorem update (f : S → ℝ) (j : S) :
    ∑ i ∈ done S (rank j+1), f i = f j + ∑ i ∈ done S (rank j), f i := by
  have h : done S (rank j+1) = insert j (done S (rank j)) := by
    ext i
    simp only [done,mem_filter,mem_univ,true_and,mem_insert]
    rw [Nat.lt_succ_iff,le_iff_eq_or_lt,(once S).eq_iff]
  rw [h,sum_insert (by simp [done])]
theorem full (S : Finset ℕ) : done S S.card = univ := by
  ext i
  simp [done,limit i]
theorem first {j : S} (hj : j.val ∈ largeSet S n b) {i : S} (lt : rank i < rank j) :
    i.val ∈ largeSet S n b := by
  have g : j.val < i.val := by
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (not_lt_of_ge (before h).le lt).elim
    · exact (lt.ne (congrArg rank (Subtype.ext h))).elim
    exact h
  exact mem_filter.mpr ⟨i.property,((mem_filter.mp hj).2).trans g⟩
theorem retain (Z : ∀ i, Shape U.R T i)
    (H : ℕ → SimpleGraph (Fin n))
    (initial : ∀ i ∈ largeSet S n b, U.F i ≤ H 0)
    {j : S} (hj : j.val ∈ largeSet S n b)
    (old : ∀ i < rank j, ∃ C, task U Z rank i C ∧ C ≤ H i ∧ H (i+1) = H i \ C) :
    U.F j ≤ H (rank j) := by
  suffices t : ∀ i ≤ rank j, U.F j ≤ H i from t _ le_rfl
  intro i
  induction i with
  | zero => exact fun _ => initial _ hj
  | succ i ih =>
    intro h
    obtain ⟨C,u,_,e⟩ := old i h
    obtain ⟨l,rfl⟩ := atTime ((show i < rank j from h).trans (limit j))
    have l1 := first hj (i := l) (show rank l < rank j from h)
    have ne : j.val ≠ l.val := fun k =>
      (show rank l < rank j from h).ne (congrArg rank (Subtype.ext k.symm))
    rw [e,(u l rfl).2 l1]
    intro x y hy
    exact ⟨ih (by omega) hy,fun q =>
      Set.disjoint_left.mp (U.dis _ hj _ l1 ne) (show s(x,y) ∈ (U.F j).edgeSet from hy) q⟩
include sub in
theorem countS : S.card ≤ n := by
  have u := card_le_card sub
  rw [Nat.card_Icc] at u
  omega
include sub in
theorem countFront :
    (univ.filter fun j : S => j.val ∈ largeSet S n b).card ≤ n/b.q := by
  have h := frontSize S (n/b.q/d) (n := n)
  rw [← card_image_of_injective _ (Subtype.val_injective (p := (· ∈ S)))]
  exact (card_le_card (t := largeSet S n b) (image_subset_iff.mpr fun _ t => (mem_filter.mp t).2)).trans
    ((h (fun _ t => (mem_Icc.mp (sub t)).2)).trans (Nat.div_le_self _ _))
end
end StarFinal
namespace StarFinal
open StarLink StarBridge StarGuide StarTrack StarChoice StarBud StarEarly StarSum StarLocal
open StarHost StarTwig Finset SimpleGraph Real
open scoped Classical
noncomputable section
variable {n d k q K R m : ℕ} {η γ g α D : ℝ} {S : Finset ℕ} {G J : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)}
variable {b : Constants d η} (w : Enough b n) (U : Start d b.q G S T)
    (sub : S ⊆ Icc 2 n) (tr : ∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d)
structure Forms (U : Start d b.q G S T) where
  Z : ∀ j, Shape U.R T j
  aux : S → Fin n
  blocked : ∀ x, (univ.filter fun j => x ∈ block U.R aux j).card ≤ 96*U.R.L+5
  pinned : ∀ x, (univ.filter fun j => x ∈ active U.R aux j).card ≤ 3
  own : ∀ j, (U.R.I j).Nonempty → ∃ p : Panel U.R T j (aux j), Z j = p.sh
include w sub tr in
theorem design (light : Light U.R) : Nonempty (Forms U) := by
  obtain ⟨f,fr,blk,pin⟩ := aggregate U light b.qp w.np sub
  have mk (j : S) : ∃ z : Shape U.R T j, (U.R.I j).Nonempty →
      ∃ p : Panel U.R T j (f j), z = p.sh := by
    rcases eq_empty_or_nonempty (U.R.I j) with h|h
    · exact ⟨plain T j h (lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp (sub j.property)).1),
        fun t => (t.ne_empty h).elim⟩
    have high : n/32 ≤ j.val := by
      obtain ⟨i,hi⟩ := h
      have u := (mem_filter.mp hi).2
      exact u ▸ (U.owners i).1
    obtain ⟨p⟩ := prepare U b.qp j h (tr _ j.property).1 (tr _ j.property).2
      (w.height.trans_le high) _ (fr j)
    exact ⟨p.sh,fun _ => ⟨p,rfl⟩⟩
  choose z h using mk
  exact ⟨z,f,blk,pin,h⟩
variable {U} (F : Forms U)
def flag (d : ℕ) (p : Prop) : ℝ := if p then d else 0
def expense (j : S) (x : Fin n) : ℝ :=
  32*d*b.g + flag d (x ∈ block U.R F.aux j) + flag d (x ∈ active U.R F.aux j) +
    flag d (j.val ∈ largeSet S n b)
def account (t : ℕ) (x : Fin n) := b.g*n + ∑ j ∈ done S t, expense F j x
theorem flagPos (d : ℕ) (p : Prop) : 0 ≤ flag d p := by unfold flag;split <;> positivity
theorem expensePos (j : S) (x : Fin n) : 0 ≤ expense F j x := by
  unfold expense
  have := b.gp
  exact add_nonneg (add_nonneg (add_nonneg (by positivity) (flagPos _ _))
    (flagPos _ _)) (flagPos _ _)
theorem feeFront {j : S} (hj : j.val ∈ largeSet S n b) (x : Fin n) :
    (d:ℝ) ≤ expense F j x := by
  unfold expense
  rw [show flag d (j.val ∈ largeSet S n b) = d from if_pos hj]
  have := b.gp
  exact le_add_of_nonneg_left (add_nonneg (add_nonneg (by positivity) (flagPos _ _)) (flagPos _ _))
theorem sumFlag (f : S → Prop) [DecidablePred f] (d : ℕ) :
    ∑ j, flag d (f j) = ((univ.filter f).card:ℝ)*d := by
  rw [← nsmul_eq_mul,← sum_const,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  unfold flag
  split_ifs <;> rfl
include w in
theorem Lsmall (U : Start d b.q G S T) : (96:ℝ)*U.R.L+6 ≤ b.g*n := by
  have h := b.much
  have z : (768*b.q:ℝ)*U.R.L ≤ n := by
    rw [U.size]
    exact_mod_cast Nat.mul_div_le n (768*b.q)
  have u := mul_le_mul_of_nonneg_left z b.gp.le
  have v := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg U.R.L)
  have a := w.ample
  linarith only [a,u,v]
include w sub in
theorem totalFee (t : ℕ) (x : Fin n) :
    account F t x + b.g*n ≤ band d b.g*n := by
  have lp : (96:ℝ)*U.R.L+6 ≤ b.g*n := Lsmall w U
  have u : ((univ.filter fun j => x ∈ block U.R F.aux j).card:ℝ) ≤ b.g*n := by
    have h : ((univ.filter fun j => x ∈ block U.R F.aux j).card:ℝ) ≤ 96*U.R.L+5 := by
      exact_mod_cast F.blocked x
    linarith
  have v : ((univ.filter fun j => x ∈ active U.R F.aux j).card:ℝ) ≤ b.g*n := by
    have h : ((univ.filter fun j => x ∈ active U.R F.aux j).card:ℝ) ≤ 3 := by exact_mod_cast F.pinned x
    linarith [w.ample]
  have c : ((univ.filter fun j : S => j.val ∈ largeSet S n b).card:ℝ) ≤ b.g*n := by
    have h := (Nat.cast_le (α := ℝ)).mpr (countFront (b := b) sub)
    linarith [qsmall b n,w.ample]
  have bound : ∑ j ∈ done S t, expense F j x ≤ ∑ j, expense F j x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => expensePos F i x)
  unfold account
  refine le_trans (add_le_add (add_le_add le_rfl bound) le_rfl) ?_
  simp only [expense,sum_add_distrib,sumFlag,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  unfold band
  have d0 := Nat.cast_nonneg d (α := ℝ)
  have sn := (Nat.cast_le (α := ℝ)).mpr (countS sub)
  have gp := b.gp
  linarith only [mul_le_mul_of_nonneg_right u d0,mul_le_mul_of_nonneg_right v d0,
    mul_le_mul_of_nonneg_right c d0,mul_le_mul_of_nonneg_right sn (show 0 ≤ (32:ℝ)*d*b.g by positivity)]
end
end StarFinal
namespace StarFinal
open StarLink StarBridge StarGuide StarTrack StarChoice StarBud StarEarly StarSum StarLocal
open StarHost StarTwig Finset SimpleGraph Real
open scoped Classical
noncomputable section
variable {n d k q K R m : ℕ} {η γ g α D : ℝ} {S : Finset ℕ} {G J : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)}
variable {b : Constants d η} (w : Enough b n) (U : Start d b.q G S T)
    (sub : S ⊆ Icc 2 n) (tr : ∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d)
variable {U} (F : Forms U)
def consumption (j : S) := StarBridge.vol (T j) (F.Z j).B/n
def ref (t : ℕ) := origin S η n - ∑ j ∈ done S t, consumption F j
def plan (t : ℕ) := profile (pace η) (ref F t) (account F t) t
theorem consPos (j : S) : 0 ≤ consumption F j := by
  unfold consumption StarBridge.vol wt
  positivity
include tr in
theorem volume (j : S) :
    StarBridge.vol (T j) (F.Z j).B ≤ 2*((j.val-1:ℕ):ℝ) := by
  have z := (volumeLoss (T j) (subset_univ (F.Z j).B) (tr j j.property).2).1
  have u := (tr j j.property).1.card_edgeFinset
  rw [Fintype.card_fin] at u
  refine z.trans_eq ?_
  simp only [StarBridge.vol,wt,univ_inter,card_neighborFinset_eq_degree,← Nat.cast_sum,
    sum_degrees_eq_twice_card_edges,show (T j).edgeFinset.card = j.val-1 by omega,Nat.cast_mul,Nat.cast_ofNat]
include sub tr w in
theorem consBound (j : S) : consumption F j ≤ d := by
  have le : ((j.val-1:ℕ):ℝ) ≤ n := Nat.cast_le.mpr
    ((Nat.sub_le _ _).trans (mem_Icc.mp (sub j.property)).2)
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := w.np;omega)
  have dh : (3:ℝ) ≤ d := by exact_mod_cast b.hd
  rw [consumption,div_le_iff₀ np]
  linarith only [volume tr F j,le,mul_le_mul_of_nonneg_right dh np.le,np]
theorem paid (F : Forms U) :
    ∑ j, consumption F j = massRef F.Z := by
  simp only [consumption,massRef,div_eq_mul_inv,← sum_mul]
include sub tr w in
theorem density (pu : deficit S n ≤ 1/10) (t : ℕ) :
    η/2 ≤ ref F t / n := by
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := w.np;omega)
  have hn : 2 ≤ n := by have := w.np;omega
  have l : (∑ j : S, StarBridge.vol (T j) (F.Z j).B) ≤ 2*(demand S:ℝ) := by
    unfold demand
    rw [← sum_attach S (fun i => i-1),Nat.cast_sum,mul_sum]
    exact sum_le_sum fun j _ => volume tr F j
  have u : (∑ i ∈ done S t, consumption F i) ≤ massRef F.Z := by
    rw [← paid F]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => consPos F i)
  have e := (div_le_div_of_nonneg_right l np.le).trans_eq (normalize sub hn)
  obtain ⟨_,_,_,_,a,_⟩ := StarInitial.arithmetic n η _ b.ep b.eu pu w.big
  change _ < origin S η n + 2 at a
  rw [ref,le_div_iff₀ np]
  unfold massRef at u
  linarith only [a,e,u,pu,w.big]
theorem stepRef (j : S) : ref F (rank j+1) = ref F (rank j)-consumption F j := by
  rw [ref,ref,update]
  ring
theorem stepCost (j : S) (x : Fin n) :
    account F (rank j+1) x = account F (rank j) x + expense F j x := by
  unfold account
  rw [update]
  ring
theorem envelope (j : S) (x) :
    (plan F (rank j)).hi x - (plan F (rank j+1)).hi x = consumption F j - expense F j x ∧
    (plan F (rank j)).lo x - (plan F (rank j+1)).lo x = consumption F j + expense F j x := by
  simp only [plan,profile,stepRef,stepCost]
  constructor <;> ring
theorem initial (deg : ∀ x, origin S η n ≤ StarTrack.val J x ∧ StarTrack.val J x ≤ origin S η n+b.g*n)
    (pair : ∀ x y, (n:ℝ)/2 ≤ joint J x y) (i : Test n) :
    score (plan F 0) J i ≤ 0 := by
  have zero : done S 0 = ∅ := by simp [done]
  have h := mul_nonneg b.gp.le (Nat.cast_nonneg n)
  rcases i with (x|x)|⟨x,y⟩ <;>
    simp only [StarTrack.score,plan,profile,ref,account,zero,sum_empty,sub_zero,add_zero,
      StarGuide.scale,Nat.cast_zero,mul_zero,zero_div,exp_zero,div_one]
  · linarith [(deg x).1]
  · linarith [(deg x).2]
  linarith only [pair x y,div_nonneg h (exp_pos (-pace η)).le]
include w sub in
theorem finalBound (deg : ∀ x, origin S η n ≤ StarTrack.val J x ∧ StarTrack.val J x ≤ origin S η n+b.g*n)
    (x) : (plan F S.card).hi x + b.g*n ≤ StarTrack.val J x - massRef F.Z + 5*η*n := by
  simp only [plan,profile,ref,full,paid]
  linarith only [(deg x).1,totalFee w sub F S.card x,
    mul_le_mul_of_nonneg_right b.err (Nat.cast_nonneg n),mul_nonneg b.gp.le (Nat.cast_nonneg n),
    mul_nonneg b.ep.le (Nat.cast_nonneg n)]
end
end StarFinal
namespace StarFinal
open StarLink StarBridge StarGuide StarTrack StarChoice StarBud StarEarly StarSum StarLocal
open StarHost StarTwig Finset SimpleGraph Real
open scoped Classical
noncomputable section
variable {n d k q K R m : ℕ} {η γ g α D : ℝ} {S : Finset ℕ} {G J : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)}
variable {b : Constants d η} (w : Enough b n) (U : Start d b.q G S T)
    (sub : S ⊆ Icc 2 n) (tr : ∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d)
variable {U} (F : Forms U)
open StarLedger
variable (j : S)
include w in
theorem Enough.pos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := w.np;omega)
include w sub in
theorem spread (i : ℕ) (hi : i ≤ S.card) (ok : Within (plan F i) J (b.g*n)) :
    (∀ x, |frac univ (J.neighborFinset x) - ref F i/n| ≤ band d b.g) ∧
    ∀ x y, 3/2*b.γ+5*b.g ≤ frac univ (J.neighborFinset x ∩ J.neighborFinset y) := by
  refine StarGuide.window _ _ i (hi.trans (countS sub)) (pacePos b.ep) (by have := w.np;omega)
    ok (totalFee w sub F i) ?_ ?_ b.room
  · intro x
    change account F i x ≤ σ η*n/16
    linarith only [totalFee w sub F i x,w.ample,mul_le_mul_of_nonneg_right b.bound (Enough.pos w).le]
  linarith [mul_le_mul_of_nonneg_right b.tiny (Enough.pos w).le,Enough.pos w]
include w sub in
theorem limits : (d:ℝ) ≤ amp d η ∧ 2*d ≤ amp d η*(plan F (rank j+1)).w :=
  priceRange (pacePos b.ep) ((Nat.succ_le_of_lt (limit j)).trans (countS sub))
    (by have := w.np;omega) (le_refl (amp d η))
include sub in
theorem payment (x : Fin n) :
    expense F j x ≤ ((plan F (rank j)).h x - (plan F (rank j+1)).h x) *
      (plan F (rank j+1)).w :=
  StarGuide.fee (ref F (rank j)) (ref F (rank j+1)) _ _
    ((Nat.succ_le_of_lt (limit j)).trans (countS sub)) (pacePos b.ep) x (expensePos F j x)
    (by rw [stepCost];linarith)
include w sub tr in
theorem rate (pu : deficit S n ≤ 1/10) {M l : ℝ}
    (ml : (n:ℝ)/2 ≤ M) (mu : M ≤ n) (lp : 0 ≤ l) (ln : l ≤ n) :
    (plan F (rank j+1)).w ≤ (plan F (rank j)).w * (1-2*(
      StarLedger.tariff d b.K (η/4) b.γ b.α b.g (band d b.g) (ref F (rank j)/n) n M l /
      (1-1/(4*(n:ℝ)^2)))) :=
  discount (rank j) (pacePos b.ep) w.expCap
    (w.price (density w sub tr F pu _) ml mu lp ln)
include w in
theorem deltaBound : delta b.g n ≤ 4*b.g := by
  have np := Enough.pos w
  have big : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := w.np;omega)
  have p : 1/(4*(n:ℝ)^2) ≤ b.g := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right w.ample np.le,big]
  unfold delta;linarith
include w in
theorem externalCost {M l : ℝ} (ml : (n:ℝ)/2 ≤ M) (ln : l ≤ n) :
    exterior d b.K b.g n M l ≤ 12*d*b.g := by
  have np := Enough.pos w
  have big := w.ample
  have mg : 0 < M := by linarith
  have kp : 0 < (b.K:ℝ) := by exact_mod_cast (show 0 < b.K by have := b.kp;omega)
  have x : l/(b.K:ℝ) ≤ b.g*n := by
    rw [div_le_iff₀ kp]
    linarith only [ln,mul_le_mul_of_nonneg_right b.kp' np.le]
  have u : 2*(l/b.K+1)/M ≤ 8*b.g := by
    rw [div_le_iff₀ mg]
    linarith only [x,mul_le_mul_of_nonneg_left ml b.gp.le,big]
  unfold exterior
  linarith only [mul_le_mul_of_nonneg_left (add_le_add u (deltaBound w)) (Nat.cast_nonneg d)]
theorem basic (x) : 32*d*b.g ≤ expense F j x := by
  exact le_trans (le_trans (le_add_of_nonneg_right (flagPos d _))
    (le_add_of_nonneg_right (flagPos d _))) (le_add_of_nonneg_right (flagPos d _))
include w in
theorem space (slack : j.val+n/b.q/d ≤ n) :
    b.α*n ≤ (n:ℝ) - j.val := by
  have np := Enough.pos w
  have one : (1:ℝ) ≤ d := dp b.hd
  have k : 0 < (b.q:ℝ) := by exact_mod_cast (show 0 < b.q by have := b.qp;omega)
  have x : (0:ℝ) < d := by linarith
  have f : (2:ℝ)*(b.q*d) ≤ n := by exact_mod_cast w.floor
  have h := Nat.div_add_mod n (b.q*d)
  have bound := Nat.mod_lt n (show 0 < b.q*d by have := b.qp;have := b.hd;exact Nat.mul_pos (by omega) (by omega))
  rw [Nat.div_div_eq_div_mul] at slack
  have sm : n ≤ (b.q*d)*(n/(b.q*d)) + b.q*d := by omega
  have r : (n:ℝ) ≤ (b.q:ℝ)*d*↑(n/(b.q*d):ℕ)+b.q*d := by exact_mod_cast sm
  have p : b.α*n ≤ ↑(n/(b.q*d):ℕ) := by
    apply (mul_le_mul_iff_right₀ (mul_pos k x)).mp
    linarith only [r,f,mul_le_mul_of_nonneg_right b.asmall np.le]
  have t : (j.val:ℝ)+↑(n/(b.q*d):ℕ) ≤ n := by exact_mod_cast slack
  linarith
end
end StarFinal
namespace StarFinal
open StarLink StarBridge StarGuide StarTrack StarChoice StarBud StarEarly StarSum StarLocal
open StarHost StarTwig Finset SimpleGraph Real
open scoped Classical
noncomputable section
variable {n d k q K R m : ℕ} {η γ g α D : ℝ} {S : Finset ℕ} {G J : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)}
variable {b : Constants d η} (w : Enough b n) (U : Start d b.q G S T)
    (sub : S ⊆ Icc 2 n) (tr : ∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d)
variable {U} (F : Forms U)
open StarLedger
variable (j : S) (p : Panel U.R T j (F.aux j))
include w in
theorem gap : (n:ℝ)-p.P.card ≤ b.g*n := by
  have a : (n:ℝ) ≤ p.P.card + (2*(6*U.R.L+2)+2:ℝ) := by exact_mod_cast Panel.small U p
  linarith only [a,Lsmall w U,Nat.cast_nonneg U.R.L (α := ℝ)]
include w in
theorem plenty : (n:ℝ)/2 ≤ p.P.card := by
  linarith [gap w F j p,mul_le_mul_of_nonneg_right b.tiny (Enough.pos w).le,Enough.pos w]
include w in
theorem ownerspace (owner : (U.R.I j).Nonempty) : b.α*n ≤ (p.P.card:ℝ) - p.A.card := by
  obtain ⟨i,hi⟩ := owner
  have e := (mem_filter.mp hi).2
  have le : j.val ≤ 2*n/3 := e ▸ (U.owners i).2.1
  have sm : 3*p.A.card ≤ 2*n := by
    have z : p.A.card ≤ j.val := by simpa using card_le_univ p.A
    omega
  have z : 3*(p.A.card:ℝ) ≤ 2*n := by exact_mod_cast sm
  have a : (20000:ℝ) ≤ b.q := by exact_mod_cast b.qp
  have u := dp b.hd
  have l : b.α ≤ 1/8 := by
    linarith only [b.asmall,mul_le_mul_of_nonneg_left a b.ap.le,mul_le_mul_of_nonneg_left u
      (mul_nonneg b.ap.le (Nat.cast_nonneg b.q))]
  have np := (Enough.pos w).le
  linarith only [z,mul_le_mul_of_nonneg_right l np,mul_le_mul_of_nonneg_right b.tiny np,
    gap w F j p,np]
include w in
theorem addCost (x : Fin n) :
    p.fee b.m b.g x ≤ 9*d*b.g + flag d (x ∈ active U.R F.aux j) := by
  have m : (0:ℝ) < b.m := Nat.cast_pos.mpr b.mp
  have np := Enough.pos w
  have big := plenty w F j p
  have mp : (0:ℝ) < p.P.card := by linarith
  have h : ((p.sh.B \ p.A).card:ℝ)/b.m ≤ b.g :=
    (div_le_iff₀ m).mpr (((Nat.cast_le (α := ℝ)).mpr p.pt.small).trans b.low)
  have u : 2/(p.P.card:ℝ) ≤ 4*b.g := by
    rw [div_le_iff₀ mp]
    linarith only [mul_le_mul_of_nonneg_left big b.gp.le,w.ample]
  have v : (d:ℝ)*pinFee p.X p.Y x ≤ flag d (x ∈ active U.R F.aux j) := by
    unfold pinFee
    split
    · rename_i e
      rw [mul_one]
      exact le_of_eq (if_pos ((p.included x).2 e)).symm
    rw [mul_zero]
    exact flagPos _ _
  unfold Panel.fee StarTwig.charge surcharge
  have z := mul_le_mul_of_nonneg_left (add_le_add h (add_le_add u (deltaBound w))) (Nat.cast_nonneg d)
  linarith only [v,z]
include w tr in
theorem accuracy (owner : (U.R.I j).Nonempty) (same : F.Z j = p.sh) (x : Fin n) :
    |StarTwig.target (T j) p.A p.P x - consumption F j| ≤
      3*d*b.g + flag d (x ∈ block U.R F.aux j) := by
  have room : p.A.card < p.P.card := by
    exact_mod_cast (show (p.A.card:ℝ) < p.P.card by
      linarith only [ownerspace w F j p owner,mul_pos b.ap (Enough.pos w)])
  unfold consumption
  rw [same]
  refine (bias (T j) p.pt.sub (tr _ j.property).2 p.P room x).trans (add_le_add ?_ ?_)
  · rw [div_le_iff₀ (Enough.pos w)]
    have e : ((p.sh.B \ p.A).card:ℝ) ≤ b.g*n :=
      ((Nat.cast_le (α := ℝ)).mpr p.pt.small).trans w.near
    linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg d),
      mul_le_mul_of_nonneg_left (gap w F j p) (Nat.cast_nonneg d)]
  split
  · exact flagPos _ _
  rename_i o
  exact le_of_eq (if_pos ((p.included x).1 o)).symm
include w sub in
theorem exposure (x : Fin n) :
    exterior d b.K b.g n p.P.card p.A.card + p.fee b.m b.g x ≤ expense F j x := by
  have z : (p.A.card:ℝ) ≤ n := by
    have u : (p.A.card:ℝ) ≤ j.val := by exact_mod_cast (show p.A.card ≤ j.val by simpa using card_le_univ p.A)
    exact u.trans (Nat.cast_le.mpr (mem_Icc.mp (sub j.property)).2)
  have u := externalCost w (plenty w F j p) z
  unfold expense
  have p1 := flagPos d (x ∈ block U.R F.aux j)
  have p2 := flagPos d (j.val ∈ largeSet S n b)
  linarith only [p1,p2,u,addCost w F j p x,mul_nonneg (Nat.cast_nonneg d) b.gp.le]
end
end StarFinal
namespace StarFinal
open StarLink StarBridge StarGuide StarTrack StarChoice StarBud StarEarly StarSum StarLocal
open StarHost StarTwig Finset SimpleGraph Real
open scoped Classical
noncomputable section
variable {n d k q K R m : ℕ} {η γ g α D : ℝ} {S : Finset ℕ} {G J : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)}
variable {b : Constants d η} (w : Enough b n) (U : Start d b.q G S T)
    (sub : S ⊆ Icc 2 n) (tr : ∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d)
variable {U} (F : Forms U)
open StarLedger
variable (j : S)
def job (i : ℕ) (H : SimpleGraph (Fin n)) :=
  Ready (plan F i) (plan F (i+1)) H (task U F.Z rank i) (amp d η)
include w sub tr in
theorem atFront (hj : j.val ∈ largeSet S n b) (avail : U.F j ≤ J) :
    job F (rank j) J := by
  have bound (x) : StarTrack.val (U.F j) x ≤ d := by
    obtain ⟨f,h,e⟩ := fixed U j hj (F.Z j)
    rw [← e]
    exact Nat.cast_le.mpr (physicalDegree _ _ _ h.1 (tr _ j.property).2 _)
  apply readyFixed U F.Z rank (once _) j (plan F (rank j)) (plan F (rank j+1)) J hj avail
    (r := fun _ => d)
  · intro x
    have u := limits w sub F j
    exact ⟨(bound x).trans u.1, (mul_le_mul_of_nonneg_left (bound x) (by norm_num : (0:ℝ) ≤ 2)).trans u.2⟩
  · intro x
    rw [(envelope F j x).1,(envelope F j x).2]
    have p : 0 ≤ StarTrack.val (U.F j) x := Nat.cast_nonneg _
    constructor <;> linarith only [p,bound x,consBound w sub tr F j,consPos F j,feeFront F hj x]
  · have p := discount (rank j) (pacePos b.ep) w.expCap (price := 0)
      (div_nonneg (pacePos b.ep).le (by positivity))
    rw [mul_zero,sub_zero,mul_one] at p
    exact p
  · exact fun x => (feeFront F hj x).trans (payment sub F j x)
  exact bound
include w sub tr in
theorem live (pu : deficit S n ≤ 1/10) (hj : j.val ∉ largeSet S n b)
    (ok : Within (plan F (rank j)) J (b.g*n)) : job F (rank j) J := by
  have hn : (j.val:ℝ) ≤ n := Nat.cast_le.mpr (mem_Icc.mp (sub j.property)).2
  have hd : 1 ≤ d := by have := b.hd;omega
  have e := density w sub tr F pu (rank j)
  have reg := b.reg e
  obtain ⟨cd,cw⟩ := limits w sub F j
  obtain ⟨high,co⟩ := spread w sub F _ (limit j).le ok
  have np := Enough.pos w
  have dg := mul_nonneg (Nat.cast_nonneg d) b.gp.le
  have error := mul_le_mul_of_nonneg_left (deltaBound w) (Nat.cast_nonneg d)
  have data := tr _ j.property
  rcases eq_empty_or_nonempty (U.R.I j) with free|owner
  · apply readyPlain U F.Z rank (once _) j _ _ J hj free data.1 data.2 hd
      (lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp (sub j.property)).1)
      b.kp reg w.num w.many high co (space w j (U.slack _ j.property hj)) cd cw
    · intro x
      rw [(envelope F j x).2]
      exact add_le_add le_rfl (by linarith only [basic F j x,error,dg])
    · intro x
      rw [(envelope F j x).1]
      exact sub_le_sub_left (by linarith only [basic F j x,error,dg]) _
    · exact rate w sub tr F j pu (by linarith) le_rfl (Nat.cast_nonneg _) hn
    intro x
    exact (externalCost w (by linarith : (n:ℝ)/2 ≤ n) hn).trans
      (le_trans (by linarith only [basic F j x,dg]) (payment sub F j x))
  obtain ⟨p,same⟩ := F.own j owner
  have u : (p.P.card:ℝ) ≤ n := Nat.cast_le.mpr (by simpa using card_le_univ p.P)
  have l : (p.A.card:ℝ) ≤ n := le_trans (Nat.cast_le.mpr (show p.A.card ≤ j.val by
    simpa using card_le_univ p.A)) hn
  have ext : ((p.sh.B \ p.A).card:ℝ)+b.m ≤ 3/2*b.γ*(b.α*n) :=
    (add_le_add ((Nat.cast_le (α := ℝ)).mpr p.pt.small) le_rfl).trans w.extra
  apply readyOwner U F.Z rank (once _) p same hj data.1 data.2 hd _ _ J b.kp reg w.num w.many
    high co (gap w F j p) (ownerspace w F j p owner) b.mp ext cd cw
  · intro x
    rw [(envelope F j x).2]
    have h := (abs_le.mp (accuracy w tr F j p owner same x)).2
    unfold expense
    linarith only [h,error,dg,addCost w F j p x,flagPos d (j.val ∈ largeSet S n b)]
  · intro x
    rw [(envelope F j x).1]
    have h := (abs_le.mp (accuracy w tr F j p owner same x)).1
    unfold expense
    linarith only [h,error,dg,flagPos d (x ∈ active U.R F.aux j),flagPos d (j.val ∈ largeSet S n b)]
  · exact rate w sub tr F j pu (plenty w F j p) u (Nat.cast_nonneg _) l
  exact fun x => (exposure w sub F j p x).trans (payment sub F j x)
end
end StarFinal
namespace StarFinal
open StarLink StarBridge StarGuide StarTrack StarChoice StarBud StarEarly StarSum StarLocal
open StarHost StarTwig Finset SimpleGraph Real
open scoped Classical
noncomputable section
variable {n d k q K R m : ℕ} {η γ g α D : ℝ} {S : Finset ℕ} {G J : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)}
variable {b : Constants d η} (w : Enough b n) (U : Start d b.q G S T)
    (sub : S ⊆ Icc 2 n) (tr : ∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d)
include w sub tr in
theorem close (light : Light U.R) (pu : deficit S n ≤ 1/10)
    (reg : ∀ x, |(G.degree x:ℝ) - (1-deficit S n+3/2*η)*n| ≤ η^2*n) :
    Continue U η ∧ Result d η n G S T := by
  obtain ⟨F⟩ := design w U sub tr light
  obtain ⟨J,small,old,deg,pair⟩ := seed w U pu reg
  have z := ampPos d b.hd η
  have gp := b.gp
  have np := Enough.pos w
  have n2 := w.np
  have budget := StarGuide.simultaneous n S.card (by omega) (countS sub) z
    (mul_pos gp np) w.tail
  refine trajectory U sub (by omega) tr b.ep b.eu w.fixedCost reg F.Z rank (once S) limit
    (plan F) J small z (by positivity) budget (initial F deg pair) ?_ (finalBound w sub F deg)
  intro i hi H hz acts ok
  obtain ⟨j,rfl⟩ := atTime hi
  by_cases h : j.val ∈ largeSet S n b
  · exact atFront w sub tr F j h (retain U F.Z H (by rw [hz];exact old) h acts)
  exact live w sub tr F j pu h ok
theorem packing : StarLink.Literal := by
  intro d hd η ep eu
  obtain ⟨b,N,t⟩ := asymptotic hd ep eu
  refine ⟨N,?_⟩
  intro n hn np G S T sub many tr p _ pu reg
  have w := t n hn
  obtain ⟨U,h⟩ := StarBridge.start G S T hd η p ep eu pu reg sub many tr b.q b.qp w.hn np
  exact (close w U sub tr h pu reg).2
end
end StarFinal

theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R1.H1 :=
  StarFinal.packing
