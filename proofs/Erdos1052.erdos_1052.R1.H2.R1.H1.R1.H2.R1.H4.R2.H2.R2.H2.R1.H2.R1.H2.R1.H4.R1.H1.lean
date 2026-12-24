import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H2_R1_H2_R1_H4_R1

/-! # The forced prime 8191 in the repeated-41 branch

The supplier balance on ordinary prime factors gives a forest. Its leaf bounds
control the Euler product outside the nine known primes and force 8191 to divide n.
-/

-- Credit: @tharunekam
-- Uses the canonical repeated-41 reduction by @jeffreywong7 and its registered supplier facts.

namespace Force8191Forest

def total (f : Nat → Nat) (xs : List Nat) : Nat := (xs.map f).sum

private theorem total_mono {f g : Nat → Nat} (xs : List Nat) (h : ∀ x ∈ xs, f x ≤ g x) :
    total f xs ≤ total g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    exact Nat.add_le_add (h a (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem total_perm {xs ys : List Nat} (f : Nat → Nat) (hp : xs.Perm ys) :
    total f xs = total f ys := by
  induction hp with
  | nil => rfl
  | cons a _ ih => exact congrArg (f a + ·) ih
  | swap x y zs => simp [total, Nat.add_left_comm]
  | trans _ _ hh hk => exact hh.trans hk

theorem total_subset {xs ys : List Nat} (f : Nat → Nat) (hx : xs.Nodup)
    (hin : ∀ x ∈ xs, x ∈ ys) : total f xs ≤ total f ys := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp hx
    have ay := hin a (List.mem_cons_self ..)
    have hsub : ∀ x ∈ xs, x ∈ ys.erase a := by
      intro x h
      exact (List.mem_erase_of_ne (show x ≠ a by intro heq; subst x; exact ha h)).mpr (hin x (List.mem_cons_of_mem _ h))
    rw [total_perm f (List.perm_cons_erase ay)]
    exact Nat.add_le_add_left (ih hn hsub) _

private theorem total_split (cost budget : Nat → Nat) (xs : List Nat)
    (h : ∀ x ∈ xs, cost x ≤ budget x) :
    total cost xs + total (fun x => budget x-cost x) xs = total budget xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have hhead := h a (List.mem_cons_self ..)
    have htail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    change (cost a + total cost xs) + ((budget a-cost a) + total (fun x => budget x-cost x) xs) = budget a + total budget xs
    omega

/-- Charge each nonbase budget to an eligible child. Distinct charged children
ensure that their spare budgets can be spent only once. -/
theorem charge (roots rest : List Nat) (child cost budget : Nat → Nat)
    (hcost : ∀ x ∈ roots ++ rest, cost x ≤ budget x)
    (hmem : ∀ p ∈ rest, child p ∈ roots ++ rest)
    (hdist : (rest.map child).Nodup)
    (hedge : ∀ p ∈ rest, budget p + cost (child p) ≤ budget (child p)) :
    total cost (roots ++ rest) ≤ total budget roots := by
  let spare := fun q => budget q - cost q
  have localBound : total budget rest ≤ total spare (rest.map child) := by
    have h := total_mono (f := budget) (g := fun p => spare (child p)) rest
      (fun p hp => by have := hedge p hp; dsimp [spare]; omega)
    simpa only [total, List.map_map, Function.comp_def] using h
  have dominates := total_subset spare hdist (by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact hmem p hp)
  have used := Nat.le_trans localBound dominates
  have split := total_split cost budget (roots++rest) hcost
  change total cost (roots++rest) + total spare (roots++rest) = _ at split
  rw [show total budget (roots++rest) = total budget roots + total budget rest by
    simp [total]] at split
  omega

/-- Only the larger candidate-base list must be enumerated explicitly. -/
theorem candidate_bound (seeds rest candidates : List Nat) (child cost budget : Nat → Nat)
    (hs : seeds.Nodup) (hseeds : ∀ q ∈ seeds, q ∈ candidates)
    (hcost : ∀ x ∈ seeds ++ rest, cost x ≤ budget x)
    (hmem : ∀ p ∈ rest, child p ∈ seeds ++ rest) (hdist : (rest.map child).Nodup)
    (hedge : ∀ p ∈ rest, budget p + cost (child p) ≤ budget (child p)) :
    total cost (seeds ++ rest) ≤ total budget candidates :=
  Nat.le_trans (charge seeds rest child cost budget hcost hmem hdist hedge)
    (total_subset budget hs hseeds)

/-- Budget measured in thirds of the scaled reciprocal. -/
def seedBudget (discount : Nat → Bool) (w : Nat → Nat) (q : Nat) : Nat :=
  if discount q then 4*w q else 6*w q

private theorem ratio {p q k S : Nat} {w : Nat → Nat} (hq : 1 < q)
    (hpw : (p-1)*w p = S) (hqw : (q-1)*w q = S)
    (hstep : k*(q-1) ≤ p-1) : k*w p ≤ w q := by
  apply Nat.le_of_mul_le_mul_left (c := q-1) _ (by omega)
  calc
    (q-1)*(k*w p) = (k*(q-1))*w p := by ac_rfl
    _ ≤ (p-1)*w p := Nat.mul_le_mul_right _ hstep
    _ = (q-1)*w q := hpw.trans hqw.symm

/-- For a common positive-denominator scale S, an ordinary child q pays for
an edge starting at p ≥ 2q−1. A discounted child only needs 4/3 of its own
cost when p−1 ≥ 6(q−1). -/
theorem reciprocal_charge (roots rest : List Nat) (child w : Nat → Nat)
    (discount : Nat → Bool) (S : Nat)
    (hw : ∀ p ∈ roots ++ rest, (p-1)*w p = S)
    (hq : ∀ p ∈ rest, 1 < child p)
    (hmem : ∀ p ∈ rest, child p ∈ roots ++ rest)
    (hdist : (rest.map child).Nodup)
    (hstep : ∀ p ∈ rest, 2*(child p-1) ≤ p-1)
    (hstrong : ∀ p ∈ rest, discount (child p) = true → 6*(child p-1) ≤ p-1) :
    total (fun p => 3*w p) (roots ++ rest) ≤ total (seedBudget discount w) roots := by
  apply charge roots rest child
  · intro p hp
    unfold seedBudget
    split <;> omega
  · exact hmem
  · exact hdist
  · intro p hp
    have wp := hw p (List.mem_append_right _ hp)
    have wq := hw (child p) (hmem p hp)
    have cap : seedBudget discount w p ≤ 6*w p := by
      unfold seedBudget
      split <;> omega
    unfold seedBudget
    by_cases hh : discount (child p) = true
    · rw [if_pos hh]
      have bound := ratio (hq p hp) wp wq (hstrong p hp hh)
      unfold seedBudget at cap
      omega
    · rw [if_neg hh]
      have bound := ratio (hq p hp) wp wq (hstep p hp)
      unfold seedBudget at cap
      omega

end Force8191Forest

namespace Force8191ForestSupport

open Force8191Forest

def isLeaf (V : List Nat) (p : Nat) : Bool := V.all fun q => decide (¬ q ∣ p+1)
def leaves (V : List Nat) := V.filter (isLeaf V)
def denominator (V : List Nat) := (V.map (fun p => p-1)).prod
def special (q : Nat) := decide (q = 41983 ∨ q = 131071 ∨ q = 166783)
def coefficient (q : Nat) : Nat := if q = 41983 ∨ q = 131071 ∨ q = 166783 then 4 else 6

theorem mem_leaves {V : List Nat} {p : Nat} :
    p ∈ leaves V ↔ p ∈ V ∧ ∀ q ∈ V, ¬ q ∣ p+1 := by
  simp only [leaves, List.mem_filter, isLeaf, List.all_eq_true, decide_eq_true_eq]

theorem leaves_nodup {V : List Nat} (nd : V.Nodup) : (leaves V).Nodup :=
  nd.sublist (List.filter_sublist ..)

theorem denominator_exact (V : List Nat) {p : Nat} (hp : p ∈ V) :
    (p-1)*(denominator V/(p-1)) = denominator V := by
  apply Nat.mul_div_cancel'
  induction V with
  | nil => simp at hp
  | cons q qs ih =>
    obtain h | h := List.mem_cons.mp hp
    · subst q
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left ..)

theorem denominator_pos (V : List Nat) (h : ∀ p ∈ V, 1 < p) : 0 < denominator V := by
  induction V with
  | nil => exact Nat.zero_lt_one
  | cons p ps ih =>
    have hh := h p (List.mem_cons_self ..)
    change 0 < (p-1)*denominator ps
    exact Nat.mul_pos (by omega : 0 < p-1) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private noncomputable def child (V : List Nat) (p : Nat) : Nat := by
  classical
  exact if h : ∃ q ∈ V, q ∣ p+1 then Classical.choose h else 0

private theorem child_spec (V : List Nat) (p : Nat) (h : ¬isLeaf V p = true) :
    child V p ∈ V ∧ child V p ∣ p+1 := by
  classical
  have ex : ∃ q ∈ V, q ∣ p+1 := by
    by_cases hh : ∃ q ∈ V, q ∣ p+1
    · exact hh
    · apply False.elim ∘ h
      simp only [isLeaf, List.all_eq_true, decide_eq_true_eq]
      exact fun q hq hd => hh ⟨q,hq,hd⟩
  simpa only [child, dif_pos ex] using Classical.choose_spec ex

private theorem map_inj_nodup (f : Nat → Nat) (xs : List Nat) (nd : xs.Nodup)
    (hinj : ∀ p ∈ xs, ∀ r ∈ xs, f p = f r → p=r) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons p xs ih =>
    obtain ⟨noP, nd'⟩ := List.nodup_cons.mp nd
    apply List.nodup_cons.mpr
    constructor
    · intro hp
      obtain ⟨q,hq,he⟩ := List.mem_map.mp hp
      have eq := hinj q (List.mem_cons_of_mem _ hq) p (List.mem_cons_self ..) he
      exact noP (eq ▸ hq)
    · exact ih nd' (fun q hq r hr => hinj q (List.mem_cons_of_mem _ hq) r (List.mem_cons_of_mem _ hr))

private theorem triple_total (w : Nat → Nat) (xs : List Nat) :
    total (fun p => 3*w p) xs = 3*total w xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    change 3*w p + total (fun p => 3*w p) ps = 3*(w p + total w ps)
    rw [ih, Nat.mul_add]

private theorem total_perm {xs ys : List Nat} (f : Nat → Nat) (h : xs.Perm ys) :
    total f xs = total f ys := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (f a + ·) ih
  | swap x y zs => simp [total, Nat.add_left_comm]
  | trans _ _ hh hk => exact hh.trans hk

/-- For the three discounted bases, neither doubled nor quadrupled
successors are prime. The witnesses are 5 or 11 for the first kind and 3
for the second. -/
private theorem no_short {p q k : Nat} (prime : ∀ a, 1<a → a<p → p%a≠0)
    (hh : special q = true) (hk : k=2 ∨ k=4) : p+1 ≠ k*q := by
  intro he
  simp only [special, decide_eq_true_eq] at hh
  rcases hk with rfl | rfl <;> rcases hh with rfl | rfl | rfl
  · have eq : p = 83965 := by omega
    subst p; exact prime 5 (by decide) (by decide) (by decide)
  · have eq : p = 262141 := by omega
    subst p; exact prime 11 (by decide) (by decide) (by decide)
  · have eq : p = 333565 := by omega
    subst p; exact prime 5 (by decide) (by decide) (by decide)
  · have eq : p = 167931 := by omega
    subst p; exact prime 3 (by decide) (by decide) (by decide)
  · have eq : p = 524283 := by omega
    subst p; exact prime 3 (by decide) (by decide) (by decide)
  · have eq : p = 667131 := by omega
    subst p; exact prime 3 (by decide) (by decide) (by decide)

/-- A prime successor above two must use an even quotient; excluding the
two smallest quotients forces expansion by at least six. -/
theorem strong_edge {p q : Nat} (hp : 2<p) (prime : ∀ a, 1<a → a<p → p%a≠0)
    (hd : q ∣ p+1) (hh : special q = true) : 6*(q-1) ≤ p-1 := by
  have neq2 := no_short prime hh (Or.inl rfl : 2=2 ∨ 2=4)
  have neq4 := no_short prime hh (Or.inr rfl : 4=2 ∨ 4=4)
  have qo : q%2=1 := by
    simp only [special, decide_eq_true_eq] at hh
    rcases hh with rfl | rfl | rfl <;> decide
  have po := prime 2 (by decide) hp
  obtain ⟨t, ht⟩ := hd
  have te : t%2=0 := by
    have hzero : (p+1)%2=0 := by omega
    rw [ht, Nat.mul_mod, qo, Nat.one_mul, Nat.mod_mod] at hzero
    exact hzero
  have t0 : t ≠ 0 := by intro eq; simp [eq] at ht
  have t2 : t ≠ 2 := by intro eq; apply neq2; simpa [eq, Nat.mul_comm] using ht
  have t4 : t ≠ 4 := by intro eq; apply neq4; simpa [eq, Nat.mul_comm] using ht
  have six : 6≤t := by omega
  have hq : 6*q ≤ p+1 := by rw [ht, Nat.mul_comm 6]; exact Nat.mul_le_mul_left _ six
  omega

/-- A finite support with the registered unique-supplier condition. Its
reciprocal bound involves the actual leaf list only. -/
theorem support_bound (V : List Nat) (nd : V.Nodup) (large : ∀ p ∈ V, 1 < p)
    (unique : ∀ q ∈ V, ∀ p ∈ V, ∀ r ∈ V, q ∣ p+1 → q ∣ r+1 → p=r)
    (step : ∀ p ∈ V, ∀ q ∈ V, q ∣ p+1 → 2*(q-1) ≤ p-1)
    (strong : ∀ p ∈ V, ∀ q ∈ V, q ∣ p+1 → special q = true → 6*(q-1) ≤ p-1) :
    3*(V.map (fun p => denominator V/(p-1))).sum ≤
      ((leaves V).map (fun p => coefficient p*(denominator V/(p-1)))).sum := by
  let R := V.filter (fun x => !(isLeaf V x))
  let w := fun p => denominator V/(p-1)
  have perm : (leaves V ++ R).Perm V := List.filter_append_perm .. 
  have get (p : Nat) (hp : p ∈ R) : child V p ∈ V ∧ child V p ∣ p+1 :=
    child_spec V p (by simpa using (List.mem_filter.mp hp).2)
  have incl (p : Nat) (hp : p ∈ R) : p ∈ V := (List.mem_filter.mp hp).1
  have rn : R.Nodup := nd.sublist (List.filter_sublist ..)
  have inj : (R.map (child V)).Nodup := map_inj_nodup _ _ rn (by
    intro p hp r hr eq
    have pp := get p hp
    have rr := get r hr
    exact unique (child V p) pp.1 p (incl p hp) r (incl r hr) pp.2 (eq ▸ rr.2))
  have ans := reciprocal_charge (leaves V) R (child V) w special (denominator V)
    (fun p hp => denominator_exact V (perm.mem_iff.mp hp))
    (fun p hp => large _ (get p hp).1)
    (fun p hp => perm.mem_iff.mpr (get p hp).1) inj
    (fun p hp => step p (incl p hp) _ (get p hp).1 (get p hp).2)
    (fun p hp => strong p (incl p hp) _ (get p hp).1 (get p hp).2)
  rw [triple_total, total_perm w perm] at ans
  have coeffEq (q : Nat) : seedBudget special w q = coefficient q*w q := by
    by_cases eq : q = 41983 ∨ q = 131071 ∨ q = 166783 <;>
      simp [seedBudget, coefficient, special, eq]
  rw [show seedBudget special w = (fun q => coefficient q*w q) from funext coeffEq] at ans
  exact ans

end Force8191ForestSupport

/- Cleared-denominator Euler-product bounds for the repeated-41 branch. -/
namespace Force8191Euler

def eulerNum (xs : List Nat) := (xs.map (fun p => p+1)).prod

def mass (cost : Nat → Nat) (xs : List Nat) := (xs.map cost).sum

/-- A union bound on the Euler factors. Each integer cost covers L/p.
It need not divide L; the statement also allows the total cost to exceed L. -/
theorem product_bound (xs : List Nat) (L : Nat) (cost : Nat → Nat)
    (cover : ∀ p ∈ xs, L ≤ p*cost p) :
    (L-mass cost xs)*eulerNum xs ≤ L*xs.prod := by
  induction xs with
  | nil => simp [mass,eulerNum]
  | cons p ps ih =>
    have hp := cover p (by simp)
    have tail := ih (fun x hx => cover x (by simp [hx]))
    let x := L-(cost p+mass cost ps)
    have step : x*(p+1) ≤ (L-mass cost ps)*p := by
      by_cases h : cost p+mass cost ps ≤ L
      · have eq : L-mass cost ps = x+cost p := by dsimp [x]; omega
        rw [eq,Nat.add_mul,Nat.mul_add_one,Nat.mul_comm (cost p)]
        have hx : x ≤ L := Nat.sub_le .. 
        omega
      · have z : x=0 := by dsimp [x]; omega
        simp [z]
    change x*((p+1)*eulerNum ps) ≤ L*(p*ps.prod)
    calc
      _ = (x*(p+1))*eulerNum ps := by ac_rfl
      _ ≤ ((L-mass cost ps)*p)*eulerNum ps := Nat.mul_le_mul_right _ step
      _ = p*((L-mass cost ps)*eulerNum ps) := by ac_rfl
      _ ≤ p*(L*ps.prod) := Nat.mul_le_mul_left _ tail
      _ = _ := by ac_rfl

/-- If residual reciprocal mass is at most 175 per million, then the
residual Euler product is bounded by 1,000,000 / 999,825. -/
theorem residual_bound (xs : List Nat) {L : Nat} (hL : 0<L) (cost : Nat → Nat)
    (cover : ∀ p ∈ xs, L ≤ p*cost p)
    (small : 1000000*mass cost xs ≤ 175*L) :
    999825*eulerNum xs ≤ 1000000*xs.prod := by
  have b := product_bound xs L cost cover
  have le : 999825*L ≤ 1000000*(L-mass cost xs) := by omega
  apply Nat.le_of_mul_le_mul_left (c:=L) _ hL
  calc
    _ = (999825*L)*eulerNum xs := by ac_rfl
    _ ≤ (1000000*(L-mass cost xs))*eulerNum xs := Nat.mul_le_mul_right _ le
    _ ≤ 1000000*(L*xs.prod) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ b
    _ = _ := by ac_rfl

def core : List Nat := [3,5,7,13,127,163,1303,3301,3361]

private theorem prefactor {u v : Nat} (hu : 2^32 ≤ u) (hv : 41^4 ≤ v) :
    1000000*(u+1)*(v+1)*eulerNum core < 999825*(2*u*v)*core.prod := by
  let U := 2^32
  let V := 41^4
  have bu : (u+1)*U ≤ (U+1)*u := by rw [Nat.add_one_mul,Nat.add_one_mul,Nat.mul_comm u]; omega
  have bv : (v+1)*V ≤ (V+1)*v := by rw [Nat.add_one_mul,Nat.add_one_mul,Nat.mul_comm v]; omega
  have num : 1000000*(U+1)*(V+1)*eulerNum core < 999825*(2*U*V)*core.prod := by decide +kernel
  have pu : 0<u := by omega
  have pv : 0<v := by omega
  apply Nat.lt_of_mul_lt_mul_right (a:=U*V)
  calc
    _ = (1000000*eulerNum core)*(((u+1)*U)*((v+1)*V)) := by ac_rfl
    _ ≤ (1000000*eulerNum core)*(((U+1)*u)*((V+1)*v)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul bu bv)
    _ = (1000000*(U+1)*(V+1)*eulerNum core)*(u*v) := by ac_rfl
    _ < (999825*(2*U*V)*core.prod)*(u*v) := Nat.mul_lt_mul_of_pos_right num (Nat.mul_pos pu pv)
    _ = _ := by ac_rfl

/-- The exact unitary-perfect product contradicts the residual bound. -/
theorem impossible {u v : Nat} (hu : 2^32 ≤ u) (hv : 41^4 ≤ v)
    (xs : List Nat) (positive : 0 < xs.prod)
    (cap : 999825 * eulerNum xs ≤ 1000000*xs.prod)
    (balance : (u+1)*(v+1)*eulerNum core*eulerNum xs = 2*u*v*core.prod*xs.prod) : False := by
  have total := Nat.mul_lt_mul_of_pos_right (prefactor hu hv) positive
  have contradiction : 999825*(2*u*v*core.prod*xs.prod) < 999825*(2*u*v*core.prod*xs.prod) := by
    calc
      _ = ((u+1)*(v+1)*eulerNum core)*(999825*eulerNum xs) := by rw [← balance]; ac_rfl
      _ ≤ ((u+1)*(v+1)*eulerNum core)*(1000000*xs.prod) := Nat.mul_le_mul_left _ cap
      _ = (1000000*(u+1)*(v+1)*eulerNum core)*xs.prod := by ac_rfl
      _ < (999825*(2*u*v)*core.prod)*xs.prod := total
      _ = _ := by ac_rfl
  exact Nat.lt_irrefl _ contradiction

end Force8191Euler

namespace Force8191Seeds

def anchorProduct (j : Nat) : Nat :=
  #[1, 1303, 3301, 3361, 4301203, 4379383, 11094661, 14456343283][j]?.getD 0

def base (j b c : Nat) : Nat := 2 ^ b * 41 ^ c * anchorProduct j - 1

def coeff (p : Nat) : Nat := if p = 41983 ∨ p = 131071 ∨ p = 166783 then 4 else 6
def scale : Nat := 1000000000000
def price (p : Nat) : Nat := scale * coeff p / (3 * (p - 1)) + 1

/-- A cell is discarded only after checking the proposed proper divisor. -/
private def divisorAt (i : Nat) : Nat :=
  let j := i % 25
  match i / 25 with
  | 0 => #[0, 3, 0, 3, 0, 0, 0, 3, 31, 3, 0, 3, 7, 3, 7, 3, 5, 3, 5, 3, 0, 3, 0, 3, 0][j]?.getD 0
  | 1 => #[3, 43, 3, 163, 3, 0, 3, 103, 3, 73, 3, 5, 3, 5, 3, 7, 3, 7, 3, 7, 3, 0, 3, 389, 3][j]?.getD 0
  | 2 => #[23, 3, 17, 3, 0, 3, 5, 3, 5, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 7, 3, 7, 3, 7][j]?.getD 0
  | 3 => #[3, 5, 3, 5, 3, 0, 3, 73, 3, 337, 3, 0, 3, 43, 3, 0, 3, 17, 3, 0, 3, 5, 3, 5, 3][j]?.getD 0
  | 4 => #[7, 3, 7, 3, 7, 3, 0, 3, 31, 3, 47, 3, 199, 3, 0, 3, 5, 3, 5, 3, 31, 3, 193, 3, 73][j]?.getD 0
  | 5 => #[5, 3, 5, 3, 5, 3, 97, 3, 31, 3, 7, 3, 7, 3, 7, 3, 691, 3, 17, 3, 5, 3, 5, 3, 5][j]?.getD 0
  | 6 => #[3, 29, 3, 137, 3, 0, 3, 0, 3, 0, 3, 0, 3, 433, 3, 5, 3, 5, 3, 5, 3, 293, 3, 59, 3][j]?.getD 0
  | 7 => #[67, 3, 0, 3, 419, 3, 173, 3, 17, 3, 5, 3, 5, 3, 5, 3, 251, 3, 107, 3, 7, 3, 7, 3, 7][j]?.getD 0
  | 8 => #[3, 863, 3, 0, 3, 5, 3, 5, 3, 5, 3, 0, 3, 401, 3, 53, 3, 0, 3, 0, 3, 991, 3, 17, 3][j]?.getD 0
  | 9 => #[5, 3, 5, 3, 5, 3, 463, 3, 31, 3, 227, 3, 0, 3, 0, 3, 67, 3, 439, 3, 5, 3, 5, 3, 5][j]?.getD 0
  | 10 => #[7, 3, 7, 3, 7, 3, 0, 3, 0, 3, 0, 3, 19, 3, 73, 3, 5, 3, 5, 3, 73, 3, 523, 3, 0][j]?.getD 0
  | 11 => #[3, 17, 3, 71, 3, 7, 3, 7, 3, 7, 3, 5, 3, 5, 3, 701, 3, 59, 3, 0, 3, 0, 3, 101, 3][j]?.getD 0
  | 12 => #[19, 3, 23, 3, 0, 3, 5, 3, 5, 3, 7, 3, 7, 3, 7, 3, 17, 3, 563, 3, 709, 3, 0, 3, 0][j]?.getD 0
  | 13 => #[3, 5, 3, 5, 3, 191, 3, 479, 3, 349, 3, 0, 3, 0, 3, 7, 3, 7, 3, 7, 3, 5, 3, 5, 3][j]?.getD 0
  | 14 => #[41, 3, 19, 3, 23, 3, 17, 3, 0, 3, 23, 3, 61, 3, 0, 3, 5, 3, 5, 3, 7, 3, 7, 3, 7][j]?.getD 0
  | 15 => #[11, 3, 239, 3, 23, 3, 29, 3, 11, 3, 7, 3, 7, 3, 7, 3, 5, 3, 5, 3, 131, 3, 11, 3, 0][j]?.getD 0
  | 16 => #[3, 0, 3, 0, 3, 67, 3, 47, 3, 0, 3, 5, 3, 5, 3, 7, 3, 7, 3, 7, 3, 0, 3, 13, 3][j]?.getD 0
  | 17 => #[11, 3, 13, 3, 71, 3, 5, 3, 5, 3, 13, 3, 23, 3, 47, 3, 59, 3, 53, 3, 7, 3, 7, 3, 7][j]?.getD 0
  | 18 => #[3, 5, 3, 5, 3, 0, 3, 89, 3, 61, 3, 11, 3, 23, 3, 0, 3, 0, 3, 11, 3, 5, 3, 5, 3][j]?.getD 0
  | 19 => #[7, 3, 7, 3, 7, 3, 223, 3, 11, 3, 0, 3, 13, 3, 23, 3, 5, 3, 5, 3, 13, 3, 11, 3, 613][j]?.getD 0
  | 20 => #[5, 3, 5, 3, 5, 3, 47, 3, 0, 3, 373, 3, 59, 3, 43, 3, 19, 3, 0, 3, 5, 3, 5, 3, 5][j]?.getD 0
  | 21 => #[3, 0, 3, 0, 3, 7, 3, 7, 3, 7, 3, 0, 3, 47, 3, 5, 3, 5, 3, 5, 3, 673, 3, 0, 3][j]?.getD 0
  | 22 => #[0, 3, 601, 3, 0, 3, 379, 3, 29, 3, 5, 3, 5, 3, 5, 3, 53, 3, 19, 3, 0, 3, 17, 3, 139][j]?.getD 0
  | 23 => #[3, 79, 3, 569, 3, 5, 3, 5, 3, 5, 3, 0, 3, 0, 3, 7, 3, 7, 3, 7, 3, 0, 3, 71, 3][j]?.getD 0
  | 24 => #[5, 3, 5, 3, 5, 3, 19, 3, 0, 3, 911, 3, 17, 3, 107, 3, 0, 3, 37, 3, 5, 3, 5, 3, 5][j]?.getD 0
  | 25 => #[5, 3, 5, 3, 5, 3, 0, 3, 0, 3, 7, 3, 7, 3, 7, 3, 11, 3, 0, 3, 5, 3, 5, 3, 5][j]?.getD 0
  | 26 => #[3, 139, 3, 13, 3, 11, 3, 13, 3, 0, 3, 13, 3, 11, 3, 5, 3, 5, 3, 5, 3, 0, 3, 599, 3][j]?.getD 0
  | 27 => #[109, 3, 11, 3, 0, 3, 199, 3, 353, 3, 5, 3, 5, 3, 5, 3, 11, 3, 0, 3, 7, 3, 7, 3, 7][j]?.getD 0
  | 28 => #[3, 0, 3, 0, 3, 5, 3, 5, 3, 5, 3, 0, 3, 11, 3, 0, 3, 13, 3, 103, 3, 13, 3, 109, 3][j]?.getD 0
  | 29 => #[5, 3, 5, 3, 5, 3, 37, 3, 0, 3, 0, 3, 47, 3, 109, 3, 11, 3, 229, 3, 5, 3, 5, 3, 5][j]?.getD 0
  | 30 => #[7, 3, 7, 3, 7, 3, 43, 3, 11, 3, 0, 3, 23, 3, 13, 3, 5, 3, 5, 3, 0, 3, 11, 3, 17][j]?.getD 0
  | 31 => #[3, 13, 3, 179, 3, 7, 3, 7, 3, 7, 3, 5, 3, 5, 3, 0, 3, 0, 3, 11, 3, 47, 3, 557, 3][j]?.getD 0
  | 32 => #[11, 3, 19, 3, 0, 3, 5, 3, 5, 3, 7, 3, 7, 3, 7, 3, 0, 3, 43, 3, 17, 3, 11, 3, 13][j]?.getD 0
  | 33 => #[3, 5, 3, 5, 3, 0, 3, 13, 3, 0, 3, 11, 3, 37, 3, 7, 3, 7, 3, 7, 3, 5, 3, 5, 3][j]?.getD 0
  | 34 => #[11, 3, 0, 3, 17, 3, 29, 3, 11, 3, 17, 3, 0, 3, 557, 3, 5, 3, 5, 3, 7, 3, 7, 3, 7][j]?.getD 0
  | 35 => #[5, 3, 5, 3, 5, 3, 13, 3, 0, 3, 13, 3, 439, 3, 59, 3, 11, 3, 19, 3, 5, 3, 5, 3, 5][j]?.getD 0
  | 36 => #[3, 347, 3, 61, 3, 7, 3, 7, 3, 7, 3, 17, 3, 11, 3, 5, 3, 5, 3, 5, 3, 0, 3, 0, 3][j]?.getD 0
  | 37 => #[0, 3, 11, 3, 13, 3, 19, 3, 13, 3, 5, 3, 5, 3, 5, 3, 11, 3, 0, 3, 13, 3, 31, 3, 11][j]?.getD 0
  | 38 => #[3, 17, 3, 0, 3, 5, 3, 5, 3, 5, 3, 67, 3, 11, 3, 7, 3, 7, 3, 7, 3, 0, 3, 151, 3][j]?.getD 0
  | 39 => #[5, 3, 5, 3, 5, 3, 0, 3, 19, 3, 83, 3, 0, 3, 13, 3, 11, 3, 13, 3, 5, 3, 5, 3, 5][j]?.getD 0
  | _ => 0

private def gridValue (i : Nat) : Nat := base (i/125) (i/5%25 + 1) (i%5)
private def kept (i : Nat) : Bool :=
  let p := gridValue i
  let d := divisorAt i
  decide (5641 < p ∧ p ≠ 8191 ∧ ¬(1 < d ∧ d < p ∧ p % d = 0))

private def block (r : Nat) : List Nat :=
  let ix := (List.range 25).map (fun i => 25*r+i)
  (ix.filter kept).map gridValue

def grid : List Nat := (List.range 40).flatMap block

private theorem flatten_sum (rs : List Nat) :
    ((rs.flatMap block).map price).sum = (rs.map (fun i => ((block i).map price).sum)).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

private theorem block_0 : ((block 0).map price).sum = 37557639 := by decide +kernel
private theorem block_1 : ((block 1).map price).sum = 31759644 := by decide +kernel
private theorem block_2 : ((block 2).map price).sum = 3124775 := by decide +kernel
private theorem block_3 : ((block 3).map price).sum = 14173479 := by decide +kernel
private theorem block_4 : ((block 4).map price).sum = 11632 := by decide +kernel
private theorem block_5 : ((block 5).map price).sum = 0 := by decide +kernel
private theorem block_6 : ((block 6).map price).sum = 8147846 := by decide +kernel
private theorem block_7 : ((block 7).map price).sum = 446 := by decide +kernel
private theorem block_8 : ((block 8).map price).sum = 147 := by decide +kernel
private theorem block_9 : ((block 9).map price).sum = 2 := by decide +kernel
private theorem block_10 : ((block 10).map price).sum = 79436954 := by decide +kernel
private theorem block_11 : ((block 11).map price).sum = 14433 := by decide +kernel
private theorem block_12 : ((block 12).map price).sum = 13 := by decide +kernel
private theorem block_13 : ((block 13).map price).sum = 58 := by decide +kernel
private theorem block_14 : ((block 14).map price).sum = 2 := by decide +kernel
private theorem block_15 : ((block 15).map price).sum = 7 := by decide +kernel
private theorem block_16 : ((block 16).map price).sum = 241088 := by decide +kernel
private theorem block_17 : ((block 17).map price).sum = 0 := by decide +kernel
private theorem block_18 : ((block 18).map price).sum = 5676 := by decide +kernel
private theorem block_19 : ((block 19).map price).sum = 71 := by decide +kernel
private theorem block_20 : ((block 20).map price).sum = 3 := by decide +kernel
private theorem block_21 : ((block 21).map price).sum = 225 := by decide +kernel
private theorem block_22 : ((block 22).map price).sum = 244 := by decide +kernel
private theorem block_23 : ((block 23).map price).sum = 3 := by decide +kernel
private theorem block_24 : ((block 24).map price).sum = 2 := by decide +kernel
private theorem block_25 : ((block 25).map price).sum = 2788 := by decide +kernel
private theorem block_26 : ((block 26).map price).sum = 12 := by decide +kernel
private theorem block_27 : ((block 27).map price).sum = 2 := by decide +kernel
private theorem block_28 : ((block 28).map price).sum = 4 := by decide +kernel
private theorem block_29 : ((block 29).map price).sum = 2 := by decide +kernel
private theorem block_30 : ((block 30).map price).sum = 28168 := by decide +kernel
private theorem block_31 : ((block 31).map price).sum = 354 := by decide +kernel
private theorem block_32 : ((block 32).map price).sum = 2 := by decide +kernel
private theorem block_33 : ((block 33).map price).sum = 3 := by decide +kernel
private theorem block_34 : ((block 34).map price).sum = 2 := by decide +kernel
private theorem block_35 : ((block 35).map price).sum = 1 := by decide +kernel
private theorem block_36 : ((block 36).map price).sum = 2 := by decide +kernel
private theorem block_37 : ((block 37).map price).sum = 2 := by decide +kernel
private theorem block_38 : ((block 38).map price).sum = 2 := by decide +kernel
private theorem block_39 : ((block 39).map price).sum = 2 := by decide +kernel

theorem grid_total : (grid.map price).sum = 174505735 := by
  rw [grid, flatten_sum]
  change ([((block 0).map price).sum, ((block 1).map price).sum, ((block 2).map price).sum, ((block 3).map price).sum, ((block 4).map price).sum, ((block 5).map price).sum, ((block 6).map price).sum, ((block 7).map price).sum, ((block 8).map price).sum, ((block 9).map price).sum, ((block 10).map price).sum, ((block 11).map price).sum, ((block 12).map price).sum, ((block 13).map price).sum, ((block 14).map price).sum, ((block 15).map price).sum, ((block 16).map price).sum, ((block 17).map price).sum, ((block 18).map price).sum, ((block 19).map price).sum, ((block 20).map price).sum, ((block 21).map price).sum, ((block 22).map price).sum, ((block 23).map price).sum, ((block 24).map price).sum, ((block 25).map price).sum, ((block 26).map price).sum, ((block 27).map price).sum, ((block 28).map price).sum, ((block 29).map price).sum, ((block 30).map price).sum, ((block 31).map price).sum, ((block 32).map price).sum, ((block 33).map price).sum, ((block 34).map price).sum, ((block 35).map price).sum, ((block 36).map price).sum, ((block 37).map price).sum, ((block 38).map price).sum, ((block 39).map price).sum] : List Nat).sum = _
  rw [block_0, block_1, block_2, block_3, block_4, block_5, block_6, block_7, block_8, block_9, block_10, block_11, block_12, block_13, block_14, block_15, block_16, block_17, block_18, block_19, block_20, block_21, block_22, block_23, block_24, block_25, block_26, block_27, block_28, block_29, block_30, block_31, block_32, block_33, block_34, block_35, block_36, block_37, block_38, block_39]
  decide

theorem base_mem_grid {j b c p : Nat} (hj : j < 8) (hb : 1 ≤ b) (hb' : b ≤ 25)
    (hc : c < 5) (hp : p = base j b c) (hsize : 5641 < p) (hne : p ≠ 8191)
    (hprime : ∀ d, 1 < d → d < p → p % d ≠ 0) : p ∈ grid := by
  let i := 125*j + 5*(b-1) + c
  have hi : i < 1000 := by dsimp [i]; omega
  have hi0 : i / 125 = j := by dsimp [i]; omega
  have hi1 : i / 5 % 25 + 1 = b := by dsimp [i]; omega
  have hi2 : i % 5 = c := by dsimp [i]; omega
  have hv : gridValue i = p := by simpa only [gridValue, hi0, hi1, hi2] using hp.symm
  unfold grid
  apply List.mem_flatMap.mpr
  refine ⟨i/25, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨?_, ?_⟩, hv⟩⟩
  · apply List.mem_map.mpr
    exact ⟨i%25, List.mem_range.mpr (by omega), by omega⟩
  · unfold kept
    simp only [hv, decide_eq_true_eq]
    refine ⟨hsize, hne, ?_⟩
    rintro ⟨h1, h2, h3⟩
    exact hprime _ h1 h2 h3

theorem single_budget (p L : Nat) (hp : 1 < p) :
    scale * (coeff p * (L / (p-1))) ≤ (3 * price p) * L := by
  have hp0 : 0 < 3 * (p-1) := by omega
  have round := Nat.le_of_lt (Nat.lt_mul_div_succ (scale * coeff p) hp0)
  change scale * coeff p ≤ 3 * (p-1) * price p at round
  calc
    scale * (coeff p * (L / (p-1))) = (scale * coeff p) * (L / (p-1)) := by ac_rfl
    _ ≤ (3 * (p-1) * price p) * (L / (p-1)) := Nat.mul_le_mul_right _ round
    _ = (3 * price p) * ((p-1) * (L / (p-1))) := by ac_rfl
    _ ≤ (3 * price p) * L := Nat.mul_le_mul_left _ (Nat.mul_div_le L (p-1))

theorem scaled_sum (ps : List Nat) (L : Nat) (hpos : ∀ p ∈ ps, 1 < p) :
    scale * (ps.map (fun p => coeff p * (L/(p-1)))).sum ≤ (3 * (ps.map price).sum) * L := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hs := single_budget p L (hpos p (List.mem_cons_self ..))
    have ht := ih (fun q hq => hpos q (List.mem_cons_of_mem _ hq))
    simpa only [List.map_cons, List.sum_cons, Nat.mul_add, Nat.add_mul] using Nat.add_le_add hs ht

theorem subset_sum (xs ys : List Nat) (f : Nat → Nat) (nd : xs.Nodup)
    (mem : ∀ p ∈ xs, p ∈ ys) : (xs.map f).sum ≤ (ys.map f).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨np, nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨before, after, rfl⟩ := List.mem_iff_append.mp (mem p (List.mem_cons_self ..))
    have ht : ∀ q ∈ xs, q ∈ before ++ after := by
      intro q hq
      have h := mem q (List.mem_cons_of_mem _ hq)
      simp only [List.mem_append, List.mem_cons] at h ⊢
      rcases h with h | h | h
      · exact Or.inl h
      · exact False.elim (np (h ▸ hq))
      · exact Or.inr h
    have hs := ih (before ++ after) nd' ht
    simp only [List.map_cons, List.map_append, List.sum_append, List.sum_cons] at hs ⊢
    omega

/-- Applies the finite rectangle to any list of distinct admissible base primes. -/
theorem finite_budget (ps : List Nat) (L : Nat) (nd : ps.Nodup)
    (rep : ∀ p ∈ ps, ∃ j b c, j < 8 ∧ 1 ≤ b ∧ b ≤ 25 ∧ c < 5 ∧ p = base j b c)
    (size : ∀ p ∈ ps, 5641 < p) (absent : 8191 ∉ ps)
    (prime : ∀ p ∈ ps, ∀ d, 1 < d → d < p → p % d ≠ 0) :
    scale * (ps.map (fun p => coeff p * (L/(p-1)))).sum ≤ (3 * 174505735) * L := by
  have mem : ∀ p ∈ ps, p ∈ grid := by
    intro p hp
    obtain ⟨j,b,c,hj,hb,hb',hc,he⟩ := rep p hp
    exact base_mem_grid hj hb hb' hc he (size p hp) (fun h => absent (h ▸ hp)) (prime p hp)
  have sum := subset_sum ps grid price nd mem
  rw [grid_total] at sum
  exact Nat.le_trans (scaled_sum ps L (fun p hp => Nat.lt_trans (by decide) (size p hp)))
    (Nat.mul_le_mul_right L (Nat.mul_le_mul_left 3 sum))

end Force8191Seeds

/- Geometric estimates over arbitrary finite subsets of the two unbounded
coordinate rectangles for p+1=2^b 41^c C. All numerators are integers. -/
namespace Force8191Tail
private def band (s n : Nat) : List Nat :=
  match n with
  | 0 => []
  | j+1 => s :: band (s+1) j

private theorem band_mem {x s n : Nat} : x ∈ band s n ↔ s≤x ∧ x<s+n := by
  induction n generalizing s with
  | zero => simp [band]
  | succ j ih => simp only [band,List.mem_cons,ih]; omega

private def S (xs : List Nat) (f : Nat → Nat) := (xs.map f).sum

private theorem pull (xs : List Nat) (k : Nat) (f : Nat → Nat) :
    S xs (fun i => k*f i) = k*S xs f := by
  induction xs with
  | nil => simp [S]
  | cons a xs ih => simpa only [S,List.map_cons,List.sum_cons,Nat.mul_add] using congrArg (k*f a + ·) ih

private theorem map_eq (xs : List Nat) {f g : Nat → Nat} (h : ∀ i ∈ xs, f i = g i) :
    xs.map f = xs.map g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,h a (by simp),ih (fun i hi => h i (by simp [hi]))]

private theorem sum_le (xs : List Nat) {f g : Nat → Nat} (h : ∀ i ∈ xs, f i ≤ g i) :
    S xs f ≤ S xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih => exact Nat.add_le_add (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

/-- The finite geometric sum stays below its infinite-series bound,
proved without division or a limiting argument. -/
private theorem geometric (q M : Nat) (hq : 2≤q) (f : Nat → Nat) (s n : Nat)
    (cap : ∀ i ∈ band s n, q^i*f i ≤ M) :
    (q-1)*q^s*S (band s n) f ≤ q*M := by
  induction n generalizing s with
  | zero => simp [band,S]
  | succ n ih =>
    have head := cap s (by simp [band])
    have tail := ih (s+1) (fun i hi => cap i (List.mem_cons_of_mem _ hi))
    have rem : ((q-1)*q^s)*S (band (s+1) n) f ≤ M := by
      apply Nat.le_of_mul_le_mul_left (c:=q) _ (by omega)
      calc
        _ = (q-1)*q^(s+1)*S (band (s+1) n) f := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ _ := tail
    change (q-1)*q^s*(f s+S (band (s+1) n) f) ≤ _
    calc
      _ = (q-1)*(q^s*f s)+((q-1)*q^s)*S (band (s+1) n) f := by rw [Nat.mul_add,Nat.mul_assoc (q-1) (q^s) (f s)]
      _ ≤ (q-1)*M+M := Nat.add_le_add (Nat.mul_le_mul_left _ head) rem
      _ = q*M := by rw [← Nat.add_one_mul, show q-1+1=q by omega]

private def ar (i : Nat) := if i=0 then 1000 else 1
private def value (A : Nat → Nat) (i b c : Nat) := 2^b*41^c*A i-1
private def box (A : Nat → Nat) (b nb c nc : Nat) :=
  (band 0 8).flatMap fun i => (band b nb).flatMap fun j => (band c nc).map (value A i j)

private theorem flat (xs : List Nat) (g : Nat → List Nat) (f : Nat → Nat) :
    S (xs.flatMap g) f = S xs (fun i => S (g i) f) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simpa only [S,List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons] using congrArg (S (g i) f + ·) ih

private theorem box_bound {A f : Nat → Nat} {L : Nat} (b nb c nc : Nat)
    (hA : ∀ i, i<8 → 1000 ≤ A i*ar i)
    (cap : ∀ i, i<8 → ∀ j k, (2^j*41^k*A i)*f (value A i j k) ≤ 12*L) :
    (1000*(2^b*40*41^c))*S (box A b nb c nc) f ≤ (1007*984)*L := by
  let row := fun i j => S (band c nc) (fun k => f (value A i j k))
  let plane := fun i => S (band b nb) (row i)
  have rbound (i : Nat) (hi : i<8) (j : Nat) : 2^j*(40*41^c*A i*row i j) ≤ 41*(12*L) := by
    have h := geometric 41 (12*L) (by decide) (fun k => (2^j*A i)*f (value A i j k)) c nc (by
      intro k _
      calc
        _ = (2^j*41^k*A i)*f (value A i j k) := by ac_rfl
        _ ≤ _ := cap i hi j k)
    rw [pull] at h
    change 40*41^c*((2^j*A i)*row i j) ≤ _ at h
    exact (show 2^j*(40*41^c*A i*row i j) = 40*41^c*((2^j*A i)*row i j) by ac_rfl) ▸ h
  have pbound (i : Nat) (hi : i<8) : (2^b*40*41^c)*A i*plane i ≤ 984*L := by
    have h := geometric 2 (41*(12*L)) (by decide) (fun j => (40*41^c*A i)*row i j) b nb
      (fun j _ => rbound i hi j)
    rw [pull] at h
    change 1*2^b*((40*41^c*A i)*plane i) ≤ _ at h
    simpa only [Nat.one_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  have point (i : Nat) (hi : i ∈ band 0 8) :
      (1000*(2^b*40*41^c))*plane i ≤ (984*L)*ar i := by
    have hr : i<8 := (band_mem.mp hi).2
    calc
      _ ≤ ((A i*ar i)*(2^b*40*41^c))*plane i :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hA i hr))
      _ = ((2^b*40*41^c)*A i*plane i)*ar i := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (pbound i hr)
  have ht := sum_le (band 0 8) point
  rw [pull,pull] at ht
  have identifier : S (box A b nb c nc) f = S (band 0 8) plane := by
    unfold box
    rw [flat]
    apply congrArg List.sum
    apply map_eq
    intro i _
    rw [flat]
    change S (band b nb) _ = S (band b nb) (row i)
    apply congrArg List.sum
    apply map_eq
    intro j _
    simp [row,S,List.map_map,Function.comp_def]
  rw [identifier]
  have arsum : S (band 0 8) ar = 1007 := by decide +kernel
  rw [arsum] at ht
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using ht

private theorem finite_bounds (xs : List Nat) (A : Nat → Nat)
    (rep : ∀ p ∈ xs, ∃ i b c, i<8 ∧ 1≤b ∧ (26≤b ∨ 5≤c) ∧ p+1=2^b*41^c*A i) :
    ∃ B C : Nat, ∀ p ∈ xs, ∃ i b c, i<8 ∧ 1≤b ∧ b<B ∧ c<C ∧
      (26≤b ∨ 5≤c) ∧ p+1=2^b*41^c*A i := by
  induction xs with
  | nil => exact ⟨0,0,by simp⟩
  | cons p ps ih =>
    obtain ⟨i,b,c,hi,hb,t,hp⟩ := rep p (by simp)
    obtain ⟨B,C,hh⟩ := ih (fun x hx => rep x (by simp [hx]))
    refine ⟨B+b+1,C+c+1,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with eq|mem
    · subst x; exact ⟨i,b,c,hi,hb,by omega,by omega,t,hp⟩
    · obtain ⟨j,v,w,jb,vb,vt,wt,tt,xp⟩ := hh x mem
      exact ⟨j,v,w,jb,vb,by omega,by omega,tt,xp⟩

/-- Bound the complete tail over arbitrary finite sets of distinct base
primes by embedding them in two finite geometric rectangles. -/
theorem tail_bound (xs : List Nat) (L : Nat) (budget A : Nat → Nat) (nd : xs.Nodup)
    (anchors : ∀ i, i<8 → 1000 ≤ A i*(if i=0 then 1000 else 1))
    (rep : ∀ p ∈ xs, ∃ i b c, i<8 ∧ 1≤b ∧ (26≤b ∨ 5≤c) ∧ p+1=2^b*41^c*A i)
    (cap : ∀ p ∈ xs, (p+1)*budget p ≤ 12*L) : 10^12*(xs.map budget).sum ≤ 480000*L := by
  let f := fun p => if p∈xs then budget p else 0
  have eq : (xs.map budget).sum = S xs f := by
    exact congrArg List.sum (map_eq xs (fun p hp => by simp [f,hp]))
  have bound (i : Nat) (_ : i<8) (b c : Nat) :
      (2^b*41^c*A i)*f (value A i b c) ≤ 12*L := by
    by_cases h : value A i b c ∈ xs
    · have le : 2^b*41^c*A i ≤ value A i b c+1 := by unfold value; omega
      simpa [f,h] using Nat.le_trans (Nat.mul_le_mul_right (budget (value A i b c)) le) (cap _ h)
    · simp [f,h]
  obtain ⟨B,C,r⟩ := finite_bounds xs A rep
  let left := box A 26 B 0 C
  let right := box A 1 B 5 C
  have embed : ∀ p ∈ xs, p ∈ left++right := by
    intro p hp
    obtain ⟨i,b,c,hi,hb,hB,hC,ht,he⟩ := r p hp
    have vi : value A i b c = p := by unfold value; omega
    have mem (u v : Nat) (hu : u≤b) (hv : v≤c) : p ∈ box A u B v C := by
      apply List.mem_flatMap.mpr
      refine ⟨i,band_mem.mpr ⟨by omega,by omega⟩,List.mem_flatMap.mpr ?_⟩
      exact ⟨b,band_mem.mpr ⟨hu,by omega⟩,List.mem_map.mpr ⟨c,band_mem.mpr ⟨hv,by omega⟩,vi⟩⟩
    rcases ht with h|h
    · exact List.mem_append_left _ (mem 26 0 h (by omega))
    · exact List.mem_append_right _ (mem 1 5 hb h)
  have incl := Force8191Forest.total_subset f nd embed
  change S xs f ≤ S (left++right) f at incl
  have add : S (left++right) f = S left f + S right f := by simp [S]
  rw [add] at incl
  have l := box_bound (A:=A) (f:=f) (L:=L) 26 B 0 C anchors bound
  have r' := box_bound (A:=A) (f:=f) (L:=L) 1 B 5 C anchors bound
  change (1000*(2^26*40*41^0))*S left f ≤ (1007*984)*L at l
  change (1000*(2^1*40*41^5))*S right f ≤ (1007*984)*L at r'
  rw [eq]
  omega

end Force8191Tail

namespace Force8191BaseBudget

open Force8191Seeds

private theorem split_sum (xs : List Nat) (f : Nat → Nat) (t : Nat → Bool) :
    (xs.map f).sum =
      ((xs.filter t).map f).sum + ((xs.filter (fun p => !(t p))).map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : t x <;> simp [h, ih, Nat.add_assoc, Nat.add_left_comm]

private theorem anchor_numbers : ∀ j : Fin 8,
    1000 ≤ anchorProduct j * (if j.val = 0 then 1000 else 1) := by decide +kernel

private theorem tail_price (p L : Nat) (hp : 3 ≤ p) :
    (p+1) * (coeff p * (L/(p-1))) ≤ 12 * L := by
  have hc : coeff p ≤ 6 := by unfold coeff; split <;> decide
  have hfactor : p+1 ≤ 2*(p-1) := by omega
  calc
    (p+1) * (coeff p * (L/(p-1))) ≤ (2*(p-1)) * (6 * (L/(p-1))) :=
      Nat.mul_le_mul hfactor (Nat.mul_le_mul_right _ hc)
    _ = 12 * ((p-1)*(L/(p-1))) := by
      change _ = (2*6) * _
      ac_rfl
    _ ≤ 12 * L := Nat.mul_le_mul_left _ (Nat.mul_div_le L (p-1))

/-- All admissible bases, with no upper bounds on their dyadic or 41-adic
exponents. Scale is arbitrary, including scales that are not common multiples. -/
theorem budget_bound (ps : List Nat) (L : Nat) (nd : ps.Nodup)
    (rep : ∀ p ∈ ps, ∃ j b c, j < 8 ∧ 1 ≤ b ∧ p+1 = 2^b*41^c*anchorProduct j)
    (size : ∀ p ∈ ps, 5641 < p) (absent : 8191 ∉ ps)
    (prime : ∀ p ∈ ps, ∀ d, 1 < d → d < p → p % d ≠ 0) :
    10^12 * (ps.map (fun p => coeff p*(L/(p-1)))).sum ≤ 525000000 * L := by
  let t : Nat → Bool := fun p => grid.contains p
  let f : Nat → Nat := fun p => coeff p * (L/(p-1))
  let lo := ps.filter t
  let hi := ps.filter (fun p => !(t p))
  have lo_eq : ∀ p ∈ lo, p ∈ ps ∧ p ∈ grid := by
    intro p hp
    obtain ⟨hs, ht⟩ := List.mem_filter.mp hp
    exact ⟨hs, List.contains_iff_mem.mp ht⟩
  have hi_eq : ∀ p ∈ hi, p ∈ ps ∧ p ∉ grid := by
    intro p hp
    obtain ⟨hs, ht⟩ := List.mem_filter.mp hp
    refine ⟨hs, fun h => ?_⟩
    change (!(grid.contains p)) = true at ht
    simp at ht
    exact ht h
  have hndl : lo.Nodup := List.Pairwise.filter _ nd
  have hndh : hi.Nodup := List.Pairwise.filter _ nd
  have hbelow := subset_sum lo grid price hndl (fun p hp => (lo_eq p hp).2)
  rw [grid_total] at hbelow
  have hfinite : 10^12 * (lo.map f).sum ≤ (3*174505735)*L :=
    Nat.le_trans (scaled_sum lo L (fun p hp => Nat.lt_trans (by decide) (size p (lo_eq p hp).1)))
      (Nat.mul_le_mul_right L (Nat.mul_le_mul_left 3 hbelow))
  have hrep : ∀ p ∈ hi, ∃ j b c, j<8 ∧ 1≤b ∧ (26≤b ∨ 5≤c) ∧ p+1=2^b*41^c*anchorProduct j := by
    intro p hp
    obtain ⟨hps, hng⟩ := hi_eq p hp
    obtain ⟨j,b,c,hj,hb,he⟩ := rep p hps
    refine ⟨j,b,c,hj,hb, ?_,he⟩
    by_cases hb' : 25 < b
    · exact Or.inl hb'
    by_cases hc : 5 ≤ c
    · exact Or.inr hc
    apply False.elim
    apply hng
    exact base_mem_grid (j := j) (b := b) (c := c) (p := p) hj hb (by omega) (by omega)
      (by unfold base; omega) (size p hps) (fun h => absent (h ▸ hps)) (prime p hps)
  have htail := Force8191Tail.tail_bound hi L f anchorProduct hndh
    (fun j hj => anchor_numbers ⟨j,hj⟩) hrep
    (fun p hp => tail_price p L (by have h := size p (hi_eq p hp).1; omega))
  have hs := split_sum ps f t
  change (ps.map f).sum = (lo.map f).sum + (hi.map f).sum at hs
  change 10^12*(ps.map f).sum ≤ _
  rw [hs, Nat.mul_add]
  omega


end Force8191BaseBudget

namespace Force8191ForestBound

open Force8191ForestSupport

def caps : List Nat :=
  [1,1303,3301,3361,1303*3301,1303*3361,3301*3361,1303*3301*3361]

private theorem anchor_index {C : Nat} (hc : C ∈ caps) :
    ∃ j : Fin 8, C = Force8191Seeds.anchorProduct j := by
  have cert : caps.all (fun t => decide (∃ j : Fin 8, t = Force8191Seeds.anchorProduct j)) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp cert C hc)

/-- The unrestricted finite residual support has total reciprocal weight at
most 175 parts per million. The hypotheses are precisely the simple-prime
and unique-supply data available for points outside the nine-prime core. -/
theorem mass_bound (V : List Nat) (nd : V.Nodup) (large : ∀ p ∈ V, 5641<p)
    (absent : 8191 ∉ V) (prime : ∀ p ∈ V, ∀ a, 1<a → a<p → p%a≠0)
    (unique : ∀ q ∈ V, ∀ p ∈ V, ∀ r ∈ V, q ∣ p+1 → q ∣ r+1 → p=r)
    (edge : ∀ p ∈ V, ∀ q ∈ V, q ∣ p+1 → 2*q ≤ p+1)
    (represent : ∀ p ∈ V, (∀ q ∈ V, ¬q ∣ p+1) →
      ∃ b c C : Nat, 1≤b ∧ C ∈ caps ∧ p+1 = 2^b*41^c*C) :
    1000000*(V.map (fun p => denominator V/(p-1))).sum ≤ 175*denominator V := by
  have tree := support_bound V nd (fun p hp => by have := large p hp; omega) unique
    (fun p hp q hq hd => by have := edge p hp q hq hd; omega)
    (fun p hp q _ hd hh => strong_edge (by have := large p hp; omega) (prime p hp) hd hh)
  have base := Force8191BaseBudget.budget_bound (leaves V) (denominator V) (leaves_nodup nd)
    (by
      intro p hp
      obtain ⟨hV,leaf⟩ := mem_leaves.mp hp
      obtain ⟨b,c,C,hb,hC,he⟩ := represent p hV leaf
      obtain ⟨j, hj⟩ := anchor_index hC
      exact ⟨j,b,c,j.isLt,hb,hj ▸ he⟩)
    (fun p hp => large p (mem_leaves.mp hp).1)
    (fun hp => absent (mem_leaves.mp hp).1)
    (fun p hp => prime p (mem_leaves.mp hp).1)
  change 1000000000000*((leaves V).map
    (fun p => coefficient p*(denominator V/(p-1)))).sum ≤ 525000000*denominator V at base
  omega

end Force8191ForestBound

namespace Force8191Reduced

theorem residual (V : List Nat)
    (small : 1000000*(V.map (fun p => Force8191ForestSupport.denominator V/(p-1))).sum ≤
      175*Force8191ForestSupport.denominator V) (large : ∀ p∈V,1<p) :
    999825*Force8191Euler.eulerNum V ≤ 1000000*V.prod := by
  let L := Force8191ForestSupport.denominator V
  let w := fun p => L/(p-1)
  apply Force8191Euler.residual_bound V (Force8191ForestSupport.denominator_pos V large) w _ small
  intro p hp
  have h := Force8191ForestSupport.denominator_exact V hp
  change (p-1)*w p = L at h
  exact Nat.le_trans (Nat.le_of_eq h.symm) (Nat.mul_le_mul_right _ (Nat.sub_le ..))

end Force8191Reduced

namespace Force8191Supply

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow five_dvd_two_pow_add_one
   two_pow_mul_pow_of_odd_primes_eq two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

def P (n : ℕ) : Finset ℕ := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({41} : Finset ℕ))
def core : Finset ℕ := {3,5,7,13,127,163,1303,3301,3361}
def terminals : Finset ℕ := {1303,3301,3361}
def outside (n : ℕ) : Finset ℕ := P n \ core
def caps : List ℕ := [1,1303,3301,3361,1303*3301,1303*3361,3301*3361,1303*3301*3361]

private def pick (M q : ℕ) : ℕ := if q ∣ M then q else 1
private def part (M : ℕ) : ℕ := pick M 1303 * pick M 3301 * pick M 3361

private theorem part_dvd (M : ℕ) : part M ∣ M := by
  have pickDvd (q : ℕ) : pick M q ∣ M := by unfold pick; split <;> simp_all
  have h12 : Nat.Coprime (pick M 1303) (pick M 3301) := by unfold pick; split_ifs <;> decide
  have h123 : Nat.Coprime (pick M 1303 * pick M 3301) (pick M 3361) := by
    unfold pick; split_ifs <;> decide
  exact h123.mul_dvd_of_dvd_of_dvd (h12.mul_dvd_of_dvd_of_dvd (pickDvd _) (pickDvd _)) (pickDvd _)

private theorem part_mem (M : ℕ) : part M ∈ caps := by
  unfold part pick
  split_ifs <;> decide

private theorem part_odd (M : ℕ) : part M % 2 = 1 := by
  unfold part pick
  split_ifs <;> decide

private theorem dvd_part {q M : ℕ} (hq : q ∈ terminals) (hd : q ∣ M) : q ∣ part M := by
  have selected : q ∣ pick M q := by simp [pick,hd]
  simp only [terminals, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · exact (selected.mul_right _).mul_right _
  · exact (selected.mul_left _).mul_right _
  · exact selected.mul_left _

private theorem remove_terminals {p : ℕ} (podd : p % 2=1)
    (support : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 41 → q ∣ p+1 → q ∈ terminals)
    (simple : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 41 → ¬ q*q ∣ p+1) :
    ∃ b c C : ℕ, 1 ≤ b ∧ C ∈ caps ∧ p+1 = 2^b * 41^c * C := by
  let C := part (p+1)
  obtain ⟨M, hM⟩ : ∃ M : ℕ, p+1 = C*M := part_dvd (p+1)
  have nz : M ≠ 0 := by rintro rfl; simp at hM
  obtain ⟨b,c,hfac⟩ := two_pow_mul_pow_of_odd_primes_eq (z:=41) nz (by
    intro q prime q2 qM
    by_contra q41
    have hd : q ∣ p+1 := by rw [hM]; exact qM.mul_left C
    have qc : q ∣ C := dvd_part (support q prime q2 q41 hd) hd
    apply simple q prime q2 q41
    rw [hM]
    exact Nat.mul_dvd_mul qc qM)
  have hfull : p+1 = 2^b*41^c*C := calc
    p+1 = C*M := hM
    _ = C*(2^b*41^c) := congrArg (C*·) hfac
    _ = _ := Nat.mul_comm ..
  have oddC : C%2=1 := part_odd _
  have odd41 (j : ℕ) : 41^j%2=1 := by
    induction j with
    | zero => decide
    | succ j ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
  have hb : 1 ≤ b := by
    by_contra h
    have hz : b=0 := by omega
    rw [hz,pow_zero,one_mul] at hfull
    have hh : (41^c*C)%2=1 := by rw [Nat.mul_mod,odd41 c,oddC]
    omega
  exact ⟨b,c,C,hb,part_mem _,hfull⟩

structure OutsideData (n : ℕ) : Prop where
  ordinary : ∀ q ∈ P n, q.Prime ∧ q ≠ 2 ∧ q ≠ 41 ∧ q ∣ n
  base : core ⊆ P n
  balance : (2^(padicValNat 2 n)+1)*(1+41^(n.factorization 41))*
      (∏ p ∈ P n, (p+1)) = 2^(padicValNat 2 n + 1)*41^(n.factorization 41)*(∏ p ∈ P n,p)
  large : ∀ p ∈ outside n, 5641 < p
  child : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 41 → ∀ p ∈ P n, q ∣ p+1 → q ∈ P n
  unique_supplier : ∀ q ∈ P n, ∀ p ∈ P n, ∀ p' ∈ P n, q ∣ p+1 → q ∣ p'+1 → p=p'
  edge_bound : ∀ p ∈ outside n, ∀ q ∈ outside n, q ∣ p+1 → 2*q ≤ p+1
  leaf_form : ∀ p ∈ outside n, (∀ q ∈ outside n, ¬ q ∣ p+1) →
      ∃ b c C : ℕ, 1 ≤ b ∧ C ∈ caps ∧ p+1 = 2^b*41^c*C

private theorem mem_core_of_list {p : ℕ}
    (hp : p ∈ ([3,5,7,13,127,163,1303,3301,3361] : List ℕ)) : p ∈ core := by
  simpa only [core, Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
    List.not_mem_nil, or_false] using hp

set_option maxHeartbeats 1000000 in
/-- The canonical balance and supplier exclusivity, specialized to the nine forced ordinary primes. -/
theorem supply {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=41) (ha : padicValNat 2 n % 4=2)
    (h13 : 13∣n) (h127 : 127∣n) (h163 : 163∣n) (h1303 : 1303∣n)
    (h3301 : 3301∣n) (h3361 : 3361∣n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ 5641 → q ≠ 2 → q ≠ 41 →
      q ∈ ([3,5,7,13,127,163,1303,3301,3361] : List ℕ)) : OutsideData n := by
  classical
  obtain ⟨h41n,hsimp⟩ := simple_of_unique_repeated hn.2.ne' hs
  have prime41 : Nat.Prime 41 := by norm_num
  obtain ⟨hP,E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨prime41,h41n,hn.2.ne'⟩)
    (by decide) hsimp
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨ch,seed,uniq,blockedSeed,_,sq,_,_⟩ :=
    facts hP (prime_dvd_prime_pow (e:=n.factorization 41) prime41) E
  have mem {p : ℕ} (hp : p.Prime) (h2 : p≠2) (h41 : p≠41) (hd : p∣n) : p∈P n :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨hp,hd,hn.2.ne'⟩⟩,
      by simpa only [Finset.mem_singleton] using h41⟩
  have ord (p : ℕ) (hp : p∈P n) : p.Prime ∧ p≠2 ∧ p≠41 ∧ p∣n := by
    obtain ⟨inEra,h41⟩ := Finset.mem_filter.mp hp
    obtain ⟨h2,inN⟩ := Finset.mem_erase.mp inEra
    exact ⟨(Nat.mem_primeFactors.mp inN).1,h2,by simpa only [Finset.mem_singleton] using h41,
      (Nat.mem_primeFactors.mp inN).2.1⟩
  have m5 : 5∈P n := seed 5 (by norm_num) (by decide) (by decide) (five_dvd_two_pow_add_one ha)
  have m3 : 3∈P n := ch 3 (by norm_num) (by decide) (by decide) 5 m5 (by decide)
  have m13 := mem (by norm_num) (by decide) (by decide) h13
  have m7 : 7∈P n := ch 7 (by norm_num) (by decide) (by decide) 13 m13 (by decide)
  have m127 := mem (by norm_num) (by decide) (by decide) h127
  have m163 := mem (by norm_num) (by decide) (by decide) h163
  have m1303 := mem (by norm_num) (by decide) (by decide) h1303
  have m3301 := mem (by norm_num) (by decide) (by decide) h3301
  have m3361 := mem (by norm_num) (by decide) (by decide) h3361
  have hcore : core ⊆ P n := by
    intro q hq
    simp only [core,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have child' (q : ℕ) (hp : q.Prime) (h2 : q≠2) (h41 : q≠41) (p : ℕ) (hm : p∈P n)
      (hd : q∣p+1) : q∈P n := ch q hp h2 (by simpa only [Finset.mem_singleton] using h41) p hm hd
  have unique' (q : ℕ) (hq : q∈P n) := uniq q (ord q hq).1 (ord q hq).2.1
    (show q∉({41}:Finset ℕ) by simpa only [Finset.mem_singleton] using (ord q hq).2.2.1)
  have fixed {p q : ℕ} (hp : p∈outside n) (hq : q∈core) (hd : q∣p+1) : q∈terminals := by
    obtain ⟨hpP,hpn⟩ := Finset.mem_sdiff.mp hp
    simp only [core,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h := unique' 3 m3 p hpP 5 m5 hd (by decide)
      exact (hpn (h.symm ▸ (by decide : 5∈core))).elim
    · exact (blockedSeed 5 (by norm_num) (by decide) (by decide) (five_dvd_two_pow_add_one ha) p hpP hd).elim
    · have h := unique' 7 m7 p hpP 13 m13 hd (by decide)
      exact (hpn (h.symm ▸ (by decide : 13∈core))).elim
    · have h := unique' 13 m13 p hpP 3301 m3301 hd (by decide)
      exact (hpn (h.symm ▸ (by decide : 3301∈core))).elim
    · have h := unique' 127 m127 p hpP 3301 m3301 hd (by decide)
      exact (hpn (h.symm ▸ (by decide : 3301∈core))).elim
    · have h := unique' 163 m163 p hpP 1303 m1303 hd (by decide)
      exact (hpn (h.symm ▸ (by decide : 1303∈core))).elim
    all_goals decide
  refine ⟨ord,hcore,E,?_,child',unique',?_,?_⟩
  · intro p hp
    obtain ⟨hpP,hpc⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨prime,h2,h41,hd⟩ := ord p hpP
    exact lt_of_not_ge (fun hle => hpc (mem_core_of_list (hsmall p prime hd hle h2 h41)))
  · intro p hp q hq hd
    have pq := ord p (Finset.mem_sdiff.mp hp).1
    have qq := ord q (Finset.mem_sdiff.mp hq).1
    exact two_mul_le qq.1 qq.2.1 pq.1 pq.2.1 hd
  · intro p hp leaf
    have hpP := (Finset.mem_sdiff.mp hp).1
    obtain ⟨prime,h2,_,_⟩ := ord p hpP
    refine remove_terminals (prime.eq_two_or_odd.resolve_left h2) ?_ ?_
    · intro q qp q2 q41 hd
      have hqP := child' q qp q2 q41 p hpP hd
      by_cases hc : q∈core
      · exact fixed hp hc hd
      · exact (leaf q (Finset.mem_sdiff.mpr ⟨hqP,hc⟩) hd).elim
    · intro q qp q2 q41
      exact sq q qp q2 (by simpa only [Finset.mem_singleton] using q41) p hpP

end Force8191Supply

namespace Force8191Adapter

open Force8191Supply Force8191ForestSupport

/-- The nine fixed primes have been removed from the finite support. The
unique-supplier law and the classification of its leaves bound the full
remaining reciprocal mass. -/
theorem mass_bound {n : ℕ} (s : OutsideData n) (absent : ¬8191 ∣ n) :
    1000000*((outside n).toList.map (fun p => denominator (outside n).toList/(p-1))).sum ≤
      175*denominator (outside n).toList := by
  classical
  let V := (outside n).toList
  have mem (p : ℕ) : p ∈ V ↔ p ∈ outside n := by simp [V]
  have inP {p : ℕ} (hp : p ∈ V) : p ∈ P n :=
    (Finset.mem_sdiff.mp ((mem p).mp hp)).1
  have nd : V.Nodup := by
    dsimp [V]
    exact (outside n).nodup_toList
  apply Force8191ForestBound.mass_bound V nd (fun p hp => s.large p ((mem p).mp hp))
  · exact fun hp => absent (s.ordinary 8191 (inP hp)).2.2.2
  · intro p hp d dpos dlt hzero
    have prime := (s.ordinary p (inP hp)).1
    rcases (Nat.dvd_prime prime).mp (Nat.dvd_of_mod_eq_zero hzero) with h | h <;> omega
  · exact fun q hq p hp r hr => s.unique_supplier q (inP hq) p (inP hp) r (inP hr)
  · exact fun p hp q hq => s.edge_bound p ((mem p).mp hp) q ((mem q).mp hq)
  · intro p hp leaf
    exact s.leaf_form p ((mem p).mp hp) (fun q hq => leaf q ((mem q).mpr hq))

end Force8191Adapter

namespace Force8191ForestRegistered

open Force8191Supply

theorem outside_residual {n : ℕ} (s : OutsideData n) (absent : ¬8191 ∣ n) :
    999825*Force8191Euler.eulerNum (outside n).toList ≤ 1000000*(outside n).toList.prod := by
  apply Force8191Reduced.residual _ (Force8191Adapter.mass_bound s absent)
  intro p hp
  have h : p ∈ outside n := by simpa using hp
  have := s.large p h
  omega

end Force8191ForestRegistered

/- The canonical supplier balance is from @adammcarter's reduction
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1`. The target and the nine-prime
core are from @jeffreywong7's registered reduction containing this H1.
The forest estimate below bounds all other ordinary prime factors. -/
namespace Force8191Registered

private theorem core_numerator :
    (∏ p ∈ Force8191Supply.core, (p+1)) = Force8191Euler.eulerNum Force8191Euler.core := by
  decide +kernel

private theorem core_denominator :
    (∏ p ∈ Force8191Supply.core, p) = Force8191Euler.core.prod := by
  decide +kernel

private theorem split_product {n : ℕ} (s : Force8191Supply.OutsideData n) (f : ℕ → ℕ) :
    (∏ p ∈ Force8191Supply.P n, f p) =
      (∏ p ∈ Force8191Supply.core, f p) * (((Force8191Supply.outside n).toList.map f).prod) := by
  calc
    _ = (∏ p ∈ Force8191Supply.outside n, f p) * (∏ p ∈ Force8191Supply.core, f p) :=
      (Finset.prod_sdiff s.base).symm
    _ = _ := by rw [Finset.prod_map_toList, Nat.mul_comm]

/-- Split the stock kernel balance into the forced core and the residual forest. -/
private theorem split_balance {n : ℕ} (s : Force8191Supply.OutsideData n) :
    let V := (Force8191Supply.outside n).toList
    (2^(padicValNat 2 n)+1)*(41^(n.factorization 41)+1)*
      Force8191Euler.eulerNum Force8191Euler.core*Force8191Euler.eulerNum V =
      2*2^(padicValNat 2 n)*41^(n.factorization 41)*Force8191Euler.core.prod*V.prod := by
  let V := (Force8191Supply.outside n).toList
  have num : (∏ p ∈ Force8191Supply.P n, (p+1)) =
      Force8191Euler.eulerNum Force8191Euler.core * Force8191Euler.eulerNum V := by
    have h := split_product s (fun p => p+1)
    rw [core_numerator] at h
    exact h
  have den : (∏ p ∈ Force8191Supply.P n, p) = Force8191Euler.core.prod * V.prod := by
    simpa only [core_denominator,List.map_id'] using split_product s (fun p => p)
  have h := s.balance
  rw [num,den,Nat.pow_succ] at h
  simpa only [Nat.add_comm 1 (41^(n.factorization 41)),Nat.mul_assoc,Nat.mul_left_comm,
    Nat.mul_comm] using h

theorem forced {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=41) (h64 : 64 ≤ padicValNat 2 n)
    (he : 1048576 ∣ n.factorization 41) (s : Force8191Supply.OutsideData n) : 8191 ∣ n := by
  classical
  by_contra absent
  let V := (Force8191Supply.outside n).toList
  have positive : 0<V.prod := List.prod_pos_iff_forall_pos_nat.mpr (by
    intro p hp
    have hm : p ∈ Force8191Supply.outside n := Finset.mem_toList.mp hp
    exact Nat.lt_trans (by decide : 0 < 5641) (s.large p hm))
  have h41n : 41 ∣ n := (by decide : 41 ∣ 41^2).trans (((hs 41).mpr rfl).2.2)
  have prime41 : Nat.Prime 41 := by norm_num
  have epos := prime41.factorization_pos_of_dvd hn.2.ne' h41n
  have elo := Nat.le_of_dvd epos he
  have hu : 2^32 ≤ 2^(padicValNat 2 n) := Nat.pow_le_pow_right (by decide) (by omega)
  have hv : 41^4 ≤ 41^(n.factorization 41) := Nat.pow_le_pow_right (by decide) (by omega)
  exact Force8191Euler.impossible hu hv V positive
    (Force8191ForestRegistered.outside_residual s absent) (split_balance s)

end Force8191Registered

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro n hn hs ha h64 he h13 h127 h163 h1303 h3301 h3361 hsmall
  exact Force8191Registered.forced hn hs h64 he
    (Force8191Supply.supply hn hs ha h13 h127 h163 h1303 h3301 h3361 hsmall)
