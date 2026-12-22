import OMAReductions.R_mo_242171_R1

/-!
# Four-row co-bipartite unit disk graphs

Credit: @yuka30240. The checkerboard argument below uses `crossing_sign` from
JinhyeokYun's merged reduction and the induced-four-cycle geometry of Atminas
and Zamaraev. For a realizable four-row family we prove a stronger conclusion
than required: all columns have strict scores with the same four row lines.

For two rows, all exclusive columns have the same side of the row line when
both kinds of exclusive column are present. Every checkerboard then forces a
relation between a row direction and a column direction. With four rows these
constraints imply containment in one of 96 explicit integer score templates.
For completeness the finite covering includes its propositional certificate:
each inference in `contradiction20` is a case split, a logical implication,
or a contradiction. No computation oracle is invoked. All admitted entries
of the templates are checked over the integers before casting to the reals.
-/

/-! Checkerboard orientations in two cliques. No point perturbation is used. -/
noncomputable section
namespace DiskFour
open OMA.S_mo_242171 OMA.R_mo_242171_R1

def turn (a b c : Plane) : ℝ := (b 0-a 0)*(c 1-a 1)-(b 1-a 1)*(c 0-a 0)

theorem turn_cyc (a b c : Plane) : turn a b c = turn b c a := by unfold turn; ring
theorem turn_rev (a b c : Plane) : turn a b c = -turn b a c := by unfold turn; ring

def N (a b : Plane) := dist a b ≤ 1

theorem diag_turn {a b p q : Plane} (ab : N a b) (pq : N p q)
    (ap : N a p) (bq : N b q) (aq : ¬N a q) (bp : ¬N b p) :
    (0 < turn a b p ↔ 0 < turn a b q) ∧ (0 < turn a b p ↔ turn p q a < 0) ∧ turn a b p ≠ 0 := by
  have h := crossing_sign (lt_of_not_ge aq) (lt_of_not_ge bp) ab ap
    (show N q b by simpa [N,dist_comm] using bq) (show N q p by simpa [N,dist_comm] using pq)
  have k := crossing_sign (lt_of_not_ge bp) (lt_of_not_ge aq)
    (show N b a by simpa [N,dist_comm] using ab) bq (show N p a by simpa [N,dist_comm] using ap) pq
  change turn a q b * turn a q p < 0 at h
  change turn b p a * turn b p q < 0 at k
  have r1 : turn a q b = -turn a b q := by unfold turn; ring
  have r2 : turn a q p = -turn p q a := by unfold turn; ring
  have r3 : turn b p a = turn a b p := by unfold turn; ring
  have r4 : turn b p q = turn p q b := by unfold turn; ring
  rw [r1,r2,neg_mul_neg] at h
  rw [r3,r4] at k
  have e : turn a b p + turn p q a = turn a b q + turn p q b := by unfold turn; ring
  rcases mul_neg_iff.mp h with ⟨hy,hz⟩|⟨hy,hz⟩ <;> rcases mul_neg_iff.mp k with ⟨hx,hw⟩|⟨hx,hw⟩
  · exact ⟨iff_of_true hx hy,iff_of_true hx hz,hx.ne'⟩
  · exfalso; linarith
  · exfalso; linarith
  · exact ⟨iff_of_false (not_lt_of_ge hx.le) (not_lt_of_ge hy.le),iff_of_false (not_lt_of_ge hx.le) (not_lt_of_ge hz.le),hx.ne⟩

def side (C : Finset Plane) (a b : Plane) : Prop :=
  ∃ w ∈ C, (¬(N a w ↔ N b w)) ∧ 0 < turn a b w

theorem side_diag {C : Finset Plane} {a b p q : Plane} (hC : DiamLeOne (C : Set Plane))
    (hp : p ∈ C) (hq : q ∈ C) (ab : N a b) (ap : N a p) (bq : N b q) (aq : ¬N a q) (bp : ¬N b p) :
    side C a b ↔ 0 < turn a b p := by
  constructor
  · rintro ⟨w,hw,excl,h⟩
    by_cases aw : N a w
    · have bw : ¬N b w := fun bw => excl (iff_of_true aw bw)
      exact (diag_turn ab (hC _ hp _ hq) ap bq aq bp).1.mpr ((diag_turn ab (hC _ hw _ hq) aw bq aq bw).1.mp h)
    · have bw : N b w := by by_contra z; exact excl (iff_of_false aw z)
      exact (diag_turn ab (hC _ hp _ hw) ap bw aw bp).1.mpr h
  · intro h; exact ⟨p,hp,fun e => bp (e.mp ap),h⟩

theorem checker {A B : Finset Plane} (hA : DiamLeOne (A:Set Plane)) (hB : DiamLeOne (B:Set Plane))
    {a b p q : Plane} (ha : a ∈ A) (hb : b ∈ A) (hp : p ∈ B) (hq : q ∈ B)
    (ap : N a p) (bq : N b q) (aq : ¬N a q) (bp : ¬N b p) :
    (side B a b ↔ ¬side A p q) ∧ (side B b a ↔ side A p q) := by
  have z := diag_turn (hA _ ha _ hb) (hB _ hp _ hq) ap bq aq bp
  have pa : N p a := by simpa [N,dist_comm] using ap
  have qb : N q b := by simpa [N,dist_comm] using bq
  have pb : ¬N p b := by simpa [N,dist_comm] using bp
  have qa : ¬N q a := by simpa [N,dist_comm] using aq
  have w := diag_turn (hB _ hp _ hq) (hA _ ha _ hb) pa qb pb qa
  rw [side_diag hB hp hq (hA _ ha _ hb) ap bq aq bp,side_diag hA ha hb (hB _ hp _ hq) pa qb pb qa,
    side_diag hB hq hp (hA _ hb _ ha) bq ap bp aq,turn_rev b a q]
  constructor
  · rw [z.2.1]; exact ⟨fun ht => not_lt_of_ge ht.le,fun ht => lt_of_le_of_ne (le_of_not_gt ht) w.2.2⟩
  · have nz := (diag_turn (hA _ hb _ ha) (hB _ hq _ hp) bq ap bp aq).2.2
    rw [turn_rev b a q] at nz
    have y := z.1.trans (Iff.rfl : 0 < turn a b q ↔ _)
    rcases lt_or_gt_of_ne w.2.2 with h|h
    · have t := y.mp (z.2.1.mpr h); constructor <;> intro bad <;> linarith
    · have t : ¬0 < turn a b q := fun H => (not_lt_of_ge h.le) (z.2.1.mp (y.mpr H))
      constructor <;> intro H <;> first | exact h | exact lt_of_le_of_ne (by linarith) (Ne.symm nz)

end DiskFour
end


noncomputable section
namespace DiskFour
open OMA.S_mo_242171

def bit (r : Fin 16) (i : Fin 4) : Bool := r.val.testBit i.val

def exclusive (r s : Fin 16) (i j : Fin 4) : Prop := bit r i = true ∧ bit s i = false ∧ bit r j = false ∧ bit s j = true
instance exDec (r s : Fin 16) (i j : Fin 4) : Decidable (exclusive r s i j) := by unfold exclusive; infer_instance

def arrow (d : Fin 4 → Fin 4 → Bool) (i j : Fin 4) : Bool := if i<j then d i j else !(d j i)

def Compatible (f : Fin 16 → Bool) (d : Fin 4 → Fin 4 → Bool) : Prop :=
  ∀ r s i j k l, exclusive r s i j → exclusive r s k l → f r = true → f s = true → arrow d i j = arrow d k l

def Present (u : Fin 4 → Plane) (B : Finset Plane) (r : Fin 16) := ∃ p ∈ B, ∀ i, N (u i) p ↔ bit r i = true

theorem geometry_compatible {A B : Finset Plane} (a : DiamLeOne (A:Set Plane)) (b : DiamLeOne (B:Set Plane))
    (u : Fin 4 → Plane) (um : ∀ i, u i ∈ A) : ∃ f d, (∀ r, f r = true ↔ Present u B r) ∧ Compatible f d := by
  classical
  let f := fun r => decide (Present u B r)
  let d := fun i j => decide (side B (u i) (u j))
  refine ⟨f,d,fun r => decide_eq_true_iff,?_⟩
  intro r s i j k l ij kl fr fs
  obtain ⟨p,hp,pp⟩ := of_decide_eq_true fr
  obtain ⟨q,hq,qq⟩ := of_decide_eq_true fs
  have same (i j : Fin 4) (ij : exclusive r s i j) : arrow d i j = !decide (side A p q) := by
    obtain ⟨ip,iq,jp,jq⟩ := ij
    have h := checker a b (um i) (um j) hp hq ((pp i).mpr ip) ((qq j).mpr jq)
      (fun t => by simpa [iq] using (qq i).mp t) (fun t => by simpa [jp] using (pp j).mp t)
    unfold arrow
    split_ifs <;> simp only [d]
    · by_cases t : side A p q
      · simpa [t] using (show ¬side B (u i) (u j) from fun z => h.1.mp z t)
      · simp [t,h.1.mpr t]
    · by_cases t : side A p q
      · simp [t,h.2.mpr t]
      · simpa [t] using (show ¬side B (u j) (u i) from fun z => t (h.2.mp z))
  exact (same i j ij).trans (same k l kl).symm

structure Template where
  u : Fin 4 → ℤ
  a : Fin 4 → ℤ
  v : Fin 16 → ℤ
  b : Fin 16 → ℤ
  mask : Nat

def covered (T : Template) (r : Fin 16) : Bool := T.mask.testBit r.val

def certified (T : Template) : Prop := ∀ (r : Fin 16) (i : Fin 4), covered T r = true →
  if bit r i then 0 < T.a i + T.b r + T.u i*T.v r else T.a i + T.b r + T.u i*T.v r < 0
instance certDec (T : Template) : Decidable (certified T) := by unfold certified; infer_instance

end DiskFour
end


/-! Every numerical template is checked by the Lean kernel. -/
namespace DiskFour
def t0 : Template := ⟨![2,4,6,0],![0,-24,-96,0],![-400,1,13,7,37,0,25,17,-400,-400,0,-400,0,0,0,-400],![-1,-1,-27,-1,-125,0,-51,-1,1,801,0,1625,0,0,0,2497],35807⟩
theorem good0 : certified t0 := by decide +kernel
def t1 : Template := ⟨![4,2,0,6],![288,0,0,-24],![-400,-71,0,1,-400,-143,-400,-400,157,7,0,5,0,0,0,-400],![-1,-1,0,-1,1,285,801,1313,-917,-15,0,-1,0,0,0,2425],35835⟩
theorem good1 : certified t1 := by decide +kernel
def t2 : Template := ⟨![4,2,6,0],![-24,0,-96,0],![-400,13,1,7,37,25,0,17,-400,0,-400,-400,0,0,0,-400],![-1,-27,-1,-1,-125,-51,0,-1,1,0,801,1625,0,0,0,2497],36287⟩
theorem good2 : certified t2 := by decide +kernel
def t3 : Template := ⟨![2,4,0,6],![0,288,0,-24],![-400,0,-71,1,-400,-400,-143,-400,157,0,7,5,0,0,0,-400],![-1,0,-1,-1,1,801,285,1313,-917,0,-15,-1,0,0,0,2425],36349⟩
theorem good3 : certified t3 := by decide +kernel
def t4 : Template := ⟨![4,2,6,0],![288,0,-24,0],![-400,-71,0,1,157,7,0,5,-400,-143,-400,-400,0,0,0,-400],![-1,-1,0,-1,-917,-15,0,-1,1,285,801,1313,0,0,0,2425],36795⟩
theorem good4 : certified t4 := by decide +kernel
def t5 : Template := ⟨![2,4,6,0],![0,288,-24,0],![-400,0,-71,1,157,0,7,5,-400,-400,-143,-400,0,0,0,-400],![-1,0,-1,-1,-917,0,-15,-1,1,801,285,1313,0,0,0,2425],36829⟩
theorem good5 : certified t5 := by decide +kernel
def t6 : Template := ⟨![4,0,2,6],![288,0,0,-24],![-400,-71,-400,-143,0,1,-400,-400,157,7,0,0,0,5,0,-400],![-1,-1,1,285,0,-1,801,1313,-917,-15,0,0,0,-1,0,2425],41967⟩
theorem good6 : certified t6 := by decide +kernel
def t7 : Template := ⟨![2,6,4,0],![0,-96,-24,0],![-400,1,37,0,13,7,25,17,-400,-400,0,0,0,-400,0,-400],![-1,-1,-125,0,-27,-1,-51,-1,1,801,0,0,0,1625,0,2497],41975⟩
theorem good7 : certified t7 := by decide +kernel
def t8 : Template := ⟨![4,0,2,6],![288,0,0,264],![-400,-71,-400,-143,0,0,-400,-400,13,-43,0,-65,0,1,0,-400],![-1,-1,1,285,0,0,801,1313,-341,-1,0,127,0,-1,0,2137],43983⟩
theorem good8 : certified t8 := by decide +kernel
def t9 : Template := ⟨![4,2,0,6],![288,0,0,264],![-400,-71,0,0,-400,-143,-400,-400,13,-43,0,1,0,-65,0,-400],![-1,-1,0,0,1,285,801,1313,-341,-1,0,-1,0,127,0,2137],44019⟩
theorem good9 : certified t9 := by decide +kernel
def t10 : Template := ⟨![4,0,6,2],![288,0,264,0],![-400,-71,-400,-143,13,-43,0,-65,0,0,-400,-400,0,1,0,-400],![-1,-1,1,285,-341,-1,0,127,0,0,801,1313,0,-1,0,2137],44223⟩
theorem good10 : certified t10 := by decide +kernel
def t11 : Template := ⟨![4,0,6,2],![168,0,288,0],![-400,0,-400,-83,-47,-41,-59,-71,0,0,-400,-400,0,1,0,-400],![-1,0,1,165,-1,-1,67,139,0,0,801,1433,0,-1,0,2113],44285⟩
theorem good11 : certified t11 := by decide +kernel
def t12 : Template := ⟨![4,0,6,2],![288,0,-24,0],![-400,-71,-400,-143,157,7,0,0,0,1,-400,-400,0,5,0,-400],![-1,-1,1,285,-917,-15,0,0,0,-1,801,1313,0,-1,0,2425],44607⟩
theorem good12 : certified t12 := by decide +kernel
def t13 : Template := ⟨![2,6,0,4],![0,-96,0,-24],![-400,1,37,0,-400,-400,0,0,13,7,25,17,0,-400,0,-400],![-1,-1,-125,0,1,801,0,0,-27,-1,-51,-1,0,1625,0,2497],44855⟩
theorem good13 : certified t13 := by decide +kernel
def t14 : Template := ⟨![4,2,6,0],![288,0,264,0],![-400,-71,0,0,13,-43,0,1,-400,-143,-400,-400,0,-65,0,-400],![-1,-1,0,0,-341,-1,0,-1,1,285,801,1313,0,127,0,2137],44979⟩
theorem good14 : certified t14 := by decide +kernel
def t15 : Template := ⟨![4,0,2,6],![168,0,0,288],![-400,0,-400,-83,0,0,-400,-400,-47,-41,-59,-71,0,1,0,-400],![-1,0,1,165,0,0,801,1433,-1,-1,67,139,0,-1,0,2113],45005⟩
theorem good15 : certified t15 := by decide +kernel
def t16 : Template := ⟨![4,6,2,0],![-24,-96,0,0],![-400,13,37,25,1,7,0,17,-400,0,0,0,-400,-400,0,-400],![-1,-27,-125,-51,-1,-1,0,-1,1,0,0,0,801,1625,0,2497],45503⟩
theorem good16 : certified t16 := by decide +kernel
def t17 : Template := ⟨![2,0,4,6],![0,0,288,-24],![-400,0,-400,-400,-71,1,-143,-400,157,0,0,0,7,5,0,-400],![-1,0,1,801,-1,-1,285,1313,-917,0,0,0,-15,-1,0,2425],45565⟩
theorem good17 : certified t17 := by decide +kernel
def t18 : Template := ⟨![4,6,2,0],![288,-24,0,0],![-400,-71,157,7,0,1,0,5,-400,-143,0,0,-400,-400,0,-400],![-1,-1,-917,-15,0,-1,0,-1,1,285,0,0,801,1313,0,2425],45999⟩
theorem good18 : certified t18 := by decide +kernel
def t19 : Template := ⟨![2,6,4,0],![0,-24,288,0],![-400,0,157,0,-71,1,7,5,-400,-400,0,0,-143,-400,0,-400],![-1,0,-917,0,-1,-1,-15,-1,1,801,0,0,285,1313,0,2425],46069⟩
theorem good19 : certified t19 := by decide +kernel
def t20 : Template := ⟨![4,6,0,2],![288,264,0,0],![-400,-71,13,-43,-400,-143,0,-65,0,0,0,1,-400,-400,0,-400],![-1,-1,-341,-1,1,285,0,127,0,0,0,-1,801,1313,0,2137],47295⟩
theorem good20 : certified t20 := by decide +kernel
def t21 : Template := ⟨![4,6,0,2],![168,288,0,0],![-400,0,-47,-41,-400,-83,-59,-71,0,0,0,1,-400,-400,0,-400],![-1,0,-1,-1,1,165,67,139,0,0,0,-1,801,1433,0,2113],47357⟩
theorem good21 : certified t21 := by decide +kernel
def t22 : Template := ⟨![4,6,0,2],![288,-24,0,0],![-400,-71,157,7,-400,-143,0,0,0,1,0,5,-400,-400,0,-400],![-1,-1,-917,-15,1,285,0,0,0,-1,0,-1,801,1313,0,2425],47679⟩
theorem good22 : certified t22 := by decide +kernel
def t23 : Template := ⟨![4,6,0,2],![-24,-96,0,0],![-400,13,37,25,-400,0,0,0,1,7,0,17,-400,-400,0,-400],![-1,-27,-125,-51,1,0,0,0,-1,-1,0,-1,801,1625,0,2497],47903⟩
theorem good23 : certified t23 := by decide +kernel
def t24 : Template := ⟨![4,6,2,0],![288,264,0,0],![-400,-71,13,-43,0,0,0,1,-400,-143,0,-65,-400,-400,0,-400],![-1,-1,-341,-1,0,0,0,-1,1,285,0,127,801,1313,0,2137],48015⟩
theorem good24 : certified t24 := by decide +kernel
def t25 : Template := ⟨![4,2,0,6],![168,0,0,288],![-400,0,0,0,-400,-83,-400,-400,-47,-41,0,1,-59,-71,0,-400],![-1,0,0,0,1,165,801,1433,-1,-1,0,-1,67,139,0,2113],48113⟩
theorem good25 : certified t25 := by decide +kernel
def t26 : Template := ⟨![2,0,6,4],![0,0,-24,288],![-400,0,-400,-400,157,0,0,0,-71,1,-143,-400,7,5,0,-400],![-1,0,1,801,-917,0,0,0,-1,-1,285,1313,-15,-1,0,2425],48925⟩
theorem good26 : certified t26 := by decide +kernel
def t27 : Template := ⟨![2,6,0,4],![0,-24,0,288],![-400,0,157,0,-400,-400,0,0,-71,1,7,5,-143,-400,0,-400],![-1,0,-917,0,1,801,0,0,-1,-1,-15,-1,285,1313,0,2425],48949⟩
theorem good27 : certified t27 := by decide +kernel
def t28 : Template := ⟨![4,6,2,0],![168,288,0,0],![-400,0,-47,-41,0,0,0,1,-400,-83,-59,-71,-400,-400,0,-400],![-1,0,-1,-1,0,0,0,-1,1,165,67,139,801,1433,0,2113],49037⟩
theorem good28 : certified t28 := by decide +kernel
def t29 : Template := ⟨![4,2,6,0],![168,0,288,0],![-400,0,0,0,-47,-41,0,1,-400,-83,-400,-400,-59,-71,0,-400],![-1,0,0,0,-1,-1,0,-1,1,165,801,1433,67,139,0,2113],49073⟩
theorem good29 : certified t29 := by decide +kernel
def t30 : Template := ⟨![0,4,2,6],![0,288,0,-24],![-400,-400,-71,-143,0,-400,1,-400,157,0,7,0,0,0,5,-400],![-1,1,-1,285,0,801,-1,1313,-917,0,-15,0,0,0,-1,2425],50671⟩
theorem good30 : certified t30 := by decide +kernel
def t31 : Template := ⟨![6,2,4,0],![-96,0,-24,0],![-400,37,1,0,13,25,7,17,-400,0,-400,0,0,0,-400,-400],![-1,-125,-1,0,-27,-51,-1,-1,1,0,801,0,0,0,1625,2497],50679⟩
theorem good31 : certified t31 := by decide +kernel
def t32 : Template := ⟨![0,4,6,2],![0,288,264,0],![-400,-400,-71,-143,13,0,-43,-65,0,-400,0,-400,0,0,1,-400],![-1,1,-1,285,-341,0,-1,127,0,801,0,1313,0,0,-1,2137],51935⟩
theorem good32 : certified t32 := by decide +kernel
def t33 : Template := ⟨![0,4,6,2],![0,168,288,0],![-400,-400,0,-83,-47,-59,-41,-71,0,-400,0,-400,0,0,1,-400],![-1,1,0,165,-1,67,-1,139,0,801,0,1433,0,0,-1,2113],51963⟩
theorem good33 : certified t33 := by decide +kernel
def t34 : Template := ⟨![0,4,2,6],![0,288,0,264],![-400,-400,-71,-143,0,-400,0,-400,13,0,-43,-65,0,0,1,-400],![-1,1,-1,285,0,801,0,1313,-341,0,-1,127,0,0,-1,2137],52655⟩
theorem good34 : certified t34 := by decide +kernel
def t35 : Template := ⟨![2,4,0,6],![0,288,0,264],![-400,0,-71,0,-400,-400,-143,-400,13,0,-43,1,0,0,-65,-400],![-1,0,-1,0,1,801,285,1313,-341,0,-1,-1,0,0,127,2137],52725⟩
theorem good35 : certified t35 := by decide +kernel
def t36 : Template := ⟨![0,4,6,2],![0,288,-24,0],![-400,-400,-71,-143,157,0,7,0,0,-400,1,-400,0,0,5,-400],![-1,1,-1,285,-917,0,-15,0,0,801,-1,1313,0,0,-1,2425],52831⟩
theorem good36 : certified t36 := by decide +kernel
def t37 : Template := ⟨![6,2,0,4],![-96,0,0,-24],![-400,37,1,0,-400,0,-400,0,13,25,7,17,0,0,-400,-400],![-1,-125,-1,0,1,0,801,0,-27,-51,-1,-1,0,0,1625,2497],53079⟩
theorem good37 : certified t37 := by decide +kernel
def t38 : Template := ⟨![0,4,2,6],![0,168,0,288],![-400,-400,0,-83,0,-400,0,-400,-47,-59,-41,-71,0,0,1,-400],![-1,1,0,165,0,801,0,1433,-1,67,-1,139,0,0,-1,2113],53163⟩
theorem good38 : certified t38 := by decide +kernel
def t39 : Template := ⟨![2,4,6,0],![0,288,264,0],![-400,0,-71,0,13,0,-43,1,-400,-400,-143,-400,0,0,-65,-400],![-1,0,-1,0,-341,0,-1,-1,1,801,285,1313,0,0,127,2137],53205⟩
theorem good39 : certified t39 := by decide +kernel
def t40 : Template := ⟨![6,4,2,0],![-96,-24,0,0],![-400,37,13,25,1,0,7,17,-400,0,0,0,-400,0,-400,-400],![-1,-125,-27,-51,-1,0,-1,-1,1,0,0,0,801,0,1625,2497],53727⟩
theorem good40 : certified t40 := by decide +kernel
def t41 : Template := ⟨![0,2,4,6],![0,0,288,-24],![-400,-400,0,-400,-71,-143,1,-400,157,0,0,0,7,0,5,-400],![-1,1,0,801,-1,285,-1,1313,-917,0,0,0,-15,0,-1,2425],53755⟩
theorem good41 : certified t41 := by decide +kernel
def t42 : Template := ⟨![6,4,2,0],![-24,288,0,0],![-400,157,-71,7,0,0,1,5,-400,0,-143,0,-400,0,-400,-400],![-1,-917,-1,-15,0,0,-1,-1,1,0,285,0,801,0,1313,2425],54735⟩
theorem good42 : certified t42 := by decide +kernel
def t43 : Template := ⟨![6,2,4,0],![-24,0,288,0],![-400,157,0,0,-71,7,1,5,-400,0,-400,0,-143,0,-400,-400],![-1,-917,0,0,-1,-15,-1,-1,1,0,801,0,285,0,1313,2425],54771⟩
theorem good43 : certified t43 := by decide +kernel
def t44 : Template := ⟨![6,4,0,2],![264,288,0,0],![-400,13,-71,-43,-400,0,-143,-65,0,0,0,1,-400,0,-400,-400],![-1,-341,-1,-1,1,0,285,127,0,0,0,-1,801,0,1313,2137],55519⟩
theorem good44 : certified t44 := by decide +kernel
def t45 : Template := ⟨![6,4,0,2],![288,168,0,0],![-400,-47,0,-41,-400,-59,-83,-71,0,0,0,1,-400,0,-400,-400],![-1,-1,0,-1,1,67,165,139,0,0,0,-1,801,0,1433,2113],55547⟩
theorem good45 : certified t45 := by decide +kernel
def t46 : Template := ⟨![6,4,0,2],![-24,288,0,0],![-400,157,-71,7,-400,0,-143,0,0,0,1,5,-400,0,-400,-400],![-1,-917,-1,-15,1,0,285,0,0,0,-1,-1,801,0,1313,2425],56415⟩
theorem good46 : certified t46 := by decide +kernel
def t47 : Template := ⟨![6,4,0,2],![-96,-24,0,0],![-400,37,13,25,-400,0,0,0,1,0,7,17,-400,0,-400,-400],![-1,-125,-27,-51,1,0,0,0,-1,0,-1,-1,801,0,1625,2497],56607⟩
theorem good47 : certified t47 := by decide +kernel
def t48 : Template := ⟨![6,4,2,0],![264,288,0,0],![-400,13,-71,-43,0,0,0,1,-400,0,-143,-65,-400,0,-400,-400],![-1,-341,-1,-1,0,0,0,-1,1,0,285,127,801,0,1313,2137],56719⟩
theorem good48 : certified t48 := by decide +kernel
def t49 : Template := ⟨![2,4,0,6],![0,168,0,288],![-400,0,0,0,-400,-400,-83,-400,-47,0,-41,1,-59,0,-71,-400],![-1,0,0,0,1,801,165,1433,-1,0,-1,-1,67,0,139,2113],56817⟩
theorem good49 : certified t49 := by decide +kernel
def t50 : Template := ⟨![0,2,6,4],![0,0,-24,288],![-400,-400,0,-400,157,0,0,0,-71,-143,1,-400,7,0,5,-400],![-1,1,0,801,-917,0,0,0,-1,285,-1,1313,-15,0,-1,2425],57115⟩
theorem good50 : certified t50 := by decide +kernel
def t51 : Template := ⟨![6,2,0,4],![-24,0,0,288],![-400,157,0,0,-400,0,-400,0,-71,7,1,5,-143,0,-400,-400],![-1,-917,0,0,1,0,801,0,-1,-15,-1,-1,285,0,1313,2425],57171⟩
theorem good51 : certified t51 := by decide +kernel
def t52 : Template := ⟨![6,4,2,0],![288,168,0,0],![-400,-47,0,-41,0,0,0,1,-400,-59,-83,-71,-400,0,-400,-400],![-1,-1,0,-1,0,0,0,-1,1,67,165,139,801,0,1433,2113],57227⟩
theorem good52 : certified t52 := by decide +kernel
def t53 : Template := ⟨![2,4,6,0],![0,168,288,0],![-400,0,0,0,-47,0,-41,1,-400,-400,-83,-400,-59,0,-71,-400],![-1,0,0,0,-1,0,-1,-1,1,801,165,1433,67,0,139,2113],57297⟩
theorem good53 : certified t53 := by decide +kernel
def t54 : Template := ⟨![0,6,4,2],![0,288,168,0],![-400,-400,-47,-59,0,-83,-41,-71,0,-400,0,0,0,-400,1,-400],![-1,1,-1,67,0,165,-1,139,0,801,0,0,0,1433,-1,2113],58095⟩
theorem good54 : certified t54 := by decide +kernel
def t55 : Template := ⟨![0,6,4,2],![0,264,288,0],![-400,-400,13,0,-71,-143,-43,-65,0,-400,0,0,0,-400,1,-400],![-1,1,-341,0,-1,285,-1,127,0,801,0,0,0,1313,-1,2137],58103⟩
theorem good55 : certified t55 := by decide +kernel
def t56 : Template := ⟨![6,0,4,2],![288,0,168,0],![-400,-47,-400,-59,0,-41,-83,-71,0,0,-400,0,0,1,-400,-400],![-1,-1,1,67,0,-1,165,139,0,0,801,0,0,-1,1433,2113],58607⟩
theorem good56 : certified t56 := by decide +kernel
def t57 : Template := ⟨![6,0,4,2],![264,0,288,0],![-400,13,-400,0,-71,-43,-143,-65,0,0,-400,0,0,1,-400,-400],![-1,-341,1,0,-1,-1,285,127,0,0,801,0,0,-1,1313,2137],58615⟩
theorem good57 : certified t57 := by decide +kernel
def t58 : Template := ⟨![6,0,2,4],![288,0,0,120],![-400,-47,-400,-71,0,0,-400,-83,0,-29,0,-59,0,1,-400,-400],![-1,-1,1,139,0,0,801,211,0,-1,0,117,0,-1,1481,2113],60111⟩
theorem good58 : certified t58 := by decide +kernel
def t59 : Template := ⟨![6,2,0,4],![288,0,0,120],![-400,-47,0,0,-400,-71,-400,-83,0,-29,0,1,0,-59,-400,-400],![-1,-1,0,0,1,139,801,211,0,-1,0,-1,0,117,1481,2113],60147⟩
theorem good59 : certified t59 := by decide +kernel
def t60 : Template := ⟨![6,0,4,2],![288,0,120,0],![-400,-47,-400,-71,0,-29,0,-59,0,0,-400,-83,0,1,-400,-400],![-1,-1,1,139,0,-1,0,117,0,0,801,211,0,-1,1481,2113],60591⟩
theorem good60 : certified t60 := by decide +kernel
def t61 : Template := ⟨![2,6,0,4],![0,288,0,120],![-400,0,-47,0,-400,-400,-71,-83,0,0,-29,1,0,-400,-59,-400],![-1,0,-1,0,1,801,139,211,0,0,-1,-1,0,1481,117,2113],60661⟩
theorem good61 : certified t61 := by decide +kernel
def t62 : Template := ⟨![0,6,2,4],![0,288,0,168],![-400,-400,-47,-59,0,-400,0,0,0,-83,-41,-71,0,-400,1,-400],![-1,1,-1,67,0,801,0,0,0,165,-1,139,0,1433,-1,2113],60975⟩
theorem good62 : certified t62 := by decide +kernel
def t63 : Template := ⟨![6,0,2,4],![288,0,0,168],![-400,-47,-400,-59,0,0,-400,0,0,-41,-83,-71,0,1,-400,-400],![-1,-1,1,67,0,0,801,0,0,-1,165,139,0,-1,1433,2113],61007⟩
theorem good63 : certified t63 := by decide +kernel
def t64 : Template := ⟨![0,6,2,4],![0,264,0,288],![-400,-400,13,0,0,-400,0,0,-71,-143,-43,-65,0,-400,1,-400],![-1,1,-341,0,0,801,0,0,-1,285,-1,127,0,1313,-1,2137],61223⟩
theorem good64 : certified t64 := by decide +kernel
def t65 : Template := ⟨![6,0,2,4],![264,0,0,288],![-400,13,-400,0,0,0,-400,0,-71,-43,-143,-65,0,1,-400,-400],![-1,-341,1,0,0,0,801,0,-1,-1,285,127,0,-1,1313,2137],61255⟩
theorem good65 : certified t65 := by decide +kernel
def t66 : Template := ⟨![6,2,4,0],![288,0,120,0],![-400,-47,0,0,0,-29,0,1,-400,-71,-400,-83,0,-59,-400,-400],![-1,-1,0,0,0,-1,0,-1,1,139,801,211,0,117,1481,2113],61347⟩
theorem good66 : certified t66 := by decide +kernel
def t67 : Template := ⟨![2,6,4,0],![0,288,120,0],![-400,0,-47,0,0,0,-29,1,-400,-400,-71,-83,0,-400,-59,-400],![-1,0,-1,0,0,0,-1,-1,1,801,139,211,0,1481,117,2113],61381⟩
theorem good67 : certified t67 := by decide +kernel
def t68 : Template := ⟨![0,2,4,6],![0,0,288,264],![-400,-400,0,-400,-71,-143,0,-400,13,0,0,0,-43,-65,1,-400],![-1,1,0,801,-1,285,0,1313,-341,0,0,0,-1,127,-1,2137],61883⟩
theorem good68 : certified t68 := by decide +kernel
def t69 : Template := ⟨![2,0,4,6],![0,0,288,264],![-400,0,-400,-400,-71,0,-143,-400,13,0,0,0,-43,1,-65,-400],![-1,0,1,801,-1,0,285,1313,-341,0,0,0,-1,-1,127,2137],61917⟩
theorem good69 : certified t69 := by decide +kernel
def t70 : Template := ⟨![0,6,4,2],![0,-24,288,0],![-400,-400,157,0,-71,-143,7,0,0,-400,0,0,1,-400,5,-400],![-1,1,-917,0,-1,285,-15,0,0,801,0,0,-1,1313,-1,2425],62071⟩
theorem good70 : certified t70 := by decide +kernel
def t71 : Template := ⟨![6,0,2,4],![-96,0,0,-24],![-400,37,-400,0,1,0,-400,0,13,25,0,0,7,17,-400,-400],![-1,-125,1,0,-1,0,801,0,-27,-51,0,0,-1,-1,1625,2497],62295⟩
theorem good71 : certified t71 := by decide +kernel
def t72 : Template := ⟨![0,2,4,6],![0,0,168,288],![-400,-400,0,-400,0,-83,0,-400,-47,-59,0,0,-41,-71,1,-400],![-1,1,0,801,0,165,0,1433,-1,67,0,0,-1,139,-1,2113],62379⟩
theorem good72 : certified t72 := by decide +kernel
def t73 : Template := ⟨![2,6,4,0],![0,264,288,0],![-400,0,13,0,-71,0,-43,1,-400,-400,0,0,-143,-400,-65,-400],![-1,0,-341,0,-1,0,-1,-1,1,801,0,0,285,1313,127,2137],62421⟩
theorem good73 : certified t73 := by decide +kernel
def t74 : Template := ⟨![6,0,4,2],![-24,0,288,0],![-400,157,-400,0,-71,7,-143,0,0,0,-400,0,1,5,-400,-400],![-1,-917,1,0,-1,-15,285,0,0,0,801,0,-1,-1,1313,2425],62583⟩
theorem good74 : certified t74 := by decide +kernel
def t75 : Template := ⟨![6,0,4,2],![-96,0,-24,0],![-400,37,-400,0,13,25,0,0,1,0,-400,0,7,17,-400,-400],![-1,-125,1,0,-27,-51,0,0,-1,0,801,0,-1,-1,1625,2497],62775⟩
theorem good75 : certified t75 := by decide +kernel
def t76 : Template := ⟨![6,2,4,0],![264,0,288,0],![-400,13,0,0,-71,-43,0,1,-400,0,-400,0,-143,-65,-400,-400],![-1,-341,0,0,-1,-1,0,-1,1,0,801,0,285,127,1313,2137],62899⟩
theorem good76 : certified t76 := by decide +kernel
def t77 : Template := ⟨![2,0,4,6],![0,0,168,288],![-400,0,-400,-400,0,0,-83,-400,-47,0,-59,0,-41,1,-71,-400],![-1,0,1,801,0,0,165,1433,-1,0,67,0,-1,-1,139,2113],62925⟩
theorem good77 : certified t77 := by decide +kernel
def t78 : Template := ⟨![0,6,2,4],![0,-24,0,288],![-400,-400,157,0,0,-400,0,0,-71,-143,7,0,1,-400,5,-400],![-1,1,-917,0,0,801,0,0,-1,285,-15,0,-1,1313,-1,2425],63271⟩
theorem good78 : certified t78 := by decide +kernel
def t79 : Template := ⟨![6,0,2,4],![-24,0,0,288],![-400,157,-400,0,0,0,-400,0,-71,7,-143,0,1,5,-400,-400],![-1,-917,1,0,0,0,801,0,-1,-15,285,0,-1,-1,1313,2425],63303⟩
theorem good79 : certified t79 := by decide +kernel
def t80 : Template := ⟨![6,2,4,0],![288,0,168,0],![-400,-47,0,0,0,-41,0,1,-400,-59,-400,0,-83,-71,-400,-400],![-1,-1,0,0,0,-1,0,-1,1,67,801,0,165,139,1433,2113],63395⟩
theorem good80 : certified t80 := by decide +kernel
def t81 : Template := ⟨![2,6,4,0],![0,288,168,0],![-400,0,-47,0,0,0,-41,1,-400,-400,-59,0,-83,-400,-71,-400],![-1,0,-1,0,0,0,-1,-1,1,801,67,0,165,1433,139,2113],63429⟩
theorem good81 : certified t81 := by decide +kernel
def t82 : Template := ⟨![6,4,0,2],![288,120,0,0],![-400,-47,0,-29,-400,-71,0,-59,0,0,0,1,-400,-83,-400,-400],![-1,-1,0,-1,1,139,0,117,0,0,0,-1,801,211,1481,2113],63675⟩
theorem good82 : certified t82 := by decide +kernel
def t83 : Template := ⟨![4,6,0,2],![120,288,0,0],![-400,0,-47,-29,-400,0,-71,-59,0,0,0,1,-400,-400,-83,-400],![-1,0,-1,-1,1,0,139,117,0,0,0,-1,801,1481,211,2113],63709⟩
theorem good83 : certified t83 := by decide +kernel
def t84 : Template := ⟨![0,2,6,4],![0,0,288,168],![-400,-400,0,-400,-47,-59,0,0,0,-83,0,-400,-41,-71,1,-400],![-1,1,0,801,-1,67,0,0,0,165,0,1433,-1,139,-1,2113],64059⟩
theorem good84 : certified t84 := by decide +kernel
def t85 : Template := ⟨![6,2,0,4],![288,0,0,168],![-400,-47,0,0,-400,-59,-400,0,0,-41,0,1,-83,-71,-400,-400],![-1,-1,0,0,1,67,801,0,0,-1,0,-1,165,139,1433,2113],64115⟩
theorem good85 : certified t85 := by decide +kernel
def t86 : Template := ⟨![0,2,6,4],![0,0,264,288],![-400,-400,0,-400,13,0,0,0,-71,-143,0,-400,-43,-65,1,-400],![-1,1,0,801,-341,0,0,0,-1,285,0,1313,-1,127,-1,2137],64283⟩
theorem good86 : certified t86 := by decide +kernel
def t87 : Template := ⟨![6,2,0,4],![264,0,0,288],![-400,13,0,0,-400,0,-400,0,-71,-43,0,1,-143,-65,-400,-400],![-1,-341,0,0,1,0,801,0,-1,-1,0,-1,285,127,1313,2137],64339⟩
theorem good87 : certified t87 := by decide +kernel
def t88 : Template := ⟨![6,4,2,0],![288,120,0,0],![-400,-47,0,-29,0,0,0,1,-400,-71,0,-59,-400,-83,-400,-400],![-1,-1,0,-1,0,0,0,-1,1,139,0,117,801,211,1481,2113],64395⟩
theorem good88 : certified t88 := by decide +kernel
def t89 : Template := ⟨![2,4,6,0],![0,120,288,0],![-400,0,0,0,-47,0,-29,1,-400,-400,0,-400,-71,-83,-59,-400],![-1,0,0,0,-1,0,-1,-1,1,801,0,1481,139,211,117,2113],64465⟩
theorem good89 : certified t89 := by decide +kernel
def t90 : Template := ⟨![2,0,6,4],![0,0,288,168],![-400,0,-400,-400,-47,0,-59,0,0,0,-83,-400,-41,1,-71,-400],![-1,0,1,801,-1,0,67,0,0,0,165,1433,-1,-1,139,2113],64605⟩
theorem good90 : certified t90 := by decide +kernel
def t91 : Template := ⟨![2,6,0,4],![0,288,0,168],![-400,0,-47,0,-400,-400,-59,0,0,0,-41,1,-83,-400,-71,-400],![-1,0,-1,0,1,801,67,0,0,0,-1,-1,165,1433,139,2113],64629⟩
theorem good91 : certified t91 := by decide +kernel
def t92 : Template := ⟨![2,0,6,4],![0,0,264,288],![-400,0,-400,-400,13,0,0,0,-71,0,-143,-400,-43,1,-65,-400],![-1,0,1,801,-341,0,0,0,-1,0,285,1313,-1,-1,127,2137],64797⟩
theorem good92 : certified t92 := by decide +kernel
def t93 : Template := ⟨![2,6,0,4],![0,264,0,288],![-400,0,13,0,-400,-400,0,0,-71,0,-43,1,-143,-400,-65,-400],![-1,0,-341,0,1,801,0,0,-1,0,-1,-1,285,1313,127,2137],64821⟩
theorem good93 : certified t93 := by decide +kernel
def t94 : Template := ⟨![4,6,2,0],![120,288,0,0],![-400,0,-47,-29,0,0,0,1,-400,0,-71,-59,-400,-400,-83,-400],![-1,0,-1,-1,0,0,0,-1,1,0,139,117,801,1481,211,2113],64909⟩
theorem good94 : certified t94 := by decide +kernel
def t95 : Template := ⟨![4,2,6,0],![120,0,288,0],![-400,0,0,0,-47,-29,0,1,-400,0,-400,-400,-71,-59,-83,-400],![-1,0,0,0,-1,-1,0,-1,1,0,801,1481,139,117,211,2113],64945⟩
theorem good95 : certified t95 := by decide +kernel

end DiskFour
namespace DiskFour
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem contradiction20 (P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16 P17 P18 P19 P20 : Prop)
    (c0 : (P1) → (P6) → (¬P15) → (P16) → False)
    (c1 : (P1) → (P6) → (P15) → (¬P16) → False)
    (c2 : (P1) → (P10) → (¬P15) → (P17) → False)
    (c3 : (P1) → (P10) → (P15) → (¬P17) → False)
    (c4 : (P1) → (P12) → (¬P16) → (P17) → False)
    (c5 : (P1) → (P12) → (P16) → (¬P17) → False)
    (c6 : (P1) → (P14) → (¬P15) → (P16) → False)
    (c7 : (P1) → (P14) → (P15) → (¬P16) → False)
    (c8 : (P1) → (P14) → (¬P15) → (P17) → False)
    (c9 : (P1) → (P14) → (P15) → (¬P17) → False)
    (c10 : (P2) → (P5) → (P15) → (P18) → False)
    (c11 : (P2) → (P5) → (¬P15) → (¬P18) → False)
    (c12 : (P2) → (P9) → (P15) → (P19) → False)
    (c13 : (P2) → (P9) → (¬P15) → (¬P19) → False)
    (c14 : (P2) → (P12) → (¬P18) → (P19) → False)
    (c15 : (P2) → (P12) → (P18) → (¬P19) → False)
    (c16 : (P2) → (P13) → (P15) → (P18) → False)
    (c17 : (P2) → (P13) → (¬P15) → (¬P18) → False)
    (c18 : (P2) → (P13) → (P15) → (P19) → False)
    (c19 : (P2) → (P13) → (¬P15) → (¬P19) → False)
    (c20 : (P3) → (P4) → (¬P16) → (P18) → False)
    (c21 : (P3) → (P4) → (P16) → (¬P18) → False)
    (c22 : (P3) → (P8) → (¬P17) → (P19) → False)
    (c23 : (P3) → (P8) → (P17) → (¬P19) → False)
    (c24 : (P3) → (P12) → (¬P16) → (P17) → False)
    (c25 : (P3) → (P12) → (P16) → (¬P17) → False)
    (c26 : (P3) → (P12) → (¬P16) → (P18) → False)
    (c27 : (P3) → (P12) → (P16) → (¬P18) → False)
    (c28 : (P3) → (P12) → (¬P16) → (P19) → False)
    (c29 : (P3) → (P12) → (P16) → (¬P19) → False)
    (c30 : (P3) → (P13) → (¬P18) → (P19) → False)
    (c31 : (P3) → (P13) → (P18) → (¬P19) → False)
    (c32 : (P3) → (P14) → (¬P16) → (P17) → False)
    (c33 : (P3) → (P14) → (P16) → (¬P17) → False)
    (c34 : (P4) → (P9) → (P16) → (P20) → False)
    (c35 : (P4) → (P9) → (¬P16) → (¬P20) → False)
    (c36 : (P4) → (P10) → (P18) → (P20) → False)
    (c37 : (P4) → (P10) → (¬P18) → (¬P20) → False)
    (c38 : (P4) → (P11) → (P16) → (¬P18) → False)
    (c39 : (P4) → (P11) → (¬P16) → (P18) → False)
    (c40 : (P4) → (P11) → (P16) → (P20) → False)
    (c41 : (P4) → (P11) → (¬P16) → (¬P20) → False)
    (c42 : (P5) → (P8) → (¬P17) → (P20) → False)
    (c43 : (P5) → (P8) → (P17) → (¬P20) → False)
    (c44 : (P5) → (P10) → (¬P15) → (P17) → False)
    (c45 : (P5) → (P10) → (P15) → (¬P17) → False)
    (c46 : (P5) → (P10) → (¬P15) → (¬P18) → False)
    (c47 : (P5) → (P10) → (P15) → (P18) → False)
    (c48 : (P5) → (P10) → (¬P15) → (P20) → False)
    (c49 : (P5) → (P10) → (P15) → (¬P20) → False)
    (c50 : (P5) → (P11) → (P18) → (P20) → False)
    (c51 : (P5) → (P11) → (¬P18) → (¬P20) → False)
    (c52 : (P5) → (P14) → (¬P15) → (P17) → False)
    (c53 : (P5) → (P14) → (P15) → (¬P17) → False)
    (c54 : (P6) → (P8) → (¬P19) → (P20) → False)
    (c55 : (P6) → (P8) → (P19) → (¬P20) → False)
    (c56 : (P6) → (P9) → (P15) → (P19) → False)
    (c57 : (P6) → (P9) → (¬P15) → (¬P19) → False)
    (c58 : (P6) → (P9) → (P15) → (¬P16) → False)
    (c59 : (P6) → (P9) → (¬P15) → (P16) → False)
    (c60 : (P6) → (P9) → (P15) → (P20) → False)
    (c61 : (P6) → (P9) → (¬P15) → (¬P20) → False)
    (c62 : (P6) → (P11) → (P16) → (P20) → False)
    (c63 : (P6) → (P11) → (¬P16) → (¬P20) → False)
    (c64 : (P6) → (P13) → (P15) → (P19) → False)
    (c65 : (P6) → (P13) → (¬P15) → (¬P19) → False)
    (c66 : (P7) → (P8) → (¬P17) → (P19) → False)
    (c67 : (P7) → (P8) → (P17) → (¬P19) → False)
    (c68 : (P7) → (P8) → (¬P17) → (P20) → False)
    (c69 : (P7) → (P8) → (P17) → (¬P20) → False)
    (c70 : (P7) → (P9) → (¬P19) → (P20) → False)
    (c71 : (P7) → (P9) → (P19) → (¬P20) → False)
    (c72 : (P7) → (P10) → (¬P17) → (P20) → False)
    (c73 : (P7) → (P10) → (P17) → (¬P20) → False)
    (c74 : (P7) → (P12) → (¬P17) → (P19) → False)
    (c75 : (P7) → (P12) → (P17) → (¬P19) → False)
    (c76 : (P9) → (P14) → (¬P15) → (P16) → False)
    (c77 : (P9) → (P14) → (P15) → (¬P16) → False)
    (c78 : (P10) → (P13) → (P15) → (P18) → False)
    (c79 : (P10) → (P13) → (¬P15) → (¬P18) → False)
    (c80 : (P11) → (P12) → (¬P16) → (P18) → False)
    (c81 : (P11) → (P12) → (P16) → (¬P18) → False)
    (c82 : (¬P5) → (¬P10) → (¬P12) → (¬P13) → (¬P14) → False)
    (c83 : (¬P2) → (¬P10) → (¬P12) → (¬P13) → (¬P14) → False)
    (c84 : (¬P6) → (¬P9) → (¬P12) → (¬P13) → (¬P14) → False)
    (c85 : (¬P1) → (¬P9) → (¬P12) → (¬P13) → (¬P14) → False)
    (c86 : (¬P2) → (¬P6) → (¬P12) → (¬P13) → (¬P14) → False)
    (c87 : (¬P1) → (¬P5) → (¬P12) → (¬P13) → (¬P14) → False)
    (c88 : (¬P4) → (¬P10) → (¬P11) → (¬P12) → (¬P14) → False)
    (c89 : (¬P3) → (¬P10) → (¬P11) → (¬P12) → (¬P14) → False)
    (c90 : (¬P4) → (¬P5) → (¬P10) → (¬P12) → (¬P14) → False)
    (c91 : (¬P2) → (¬P3) → (¬P10) → (¬P12) → (¬P14) → False)
    (c92 : (¬P6) → (¬P8) → (¬P9) → (¬P12) → (¬P14) → False)
    (c93 : (¬P1) → (¬P8) → (¬P9) → (¬P12) → (¬P14) → False)
    (c94 : (¬P6) → (¬P7) → (¬P8) → (¬P12) → (¬P14) → False)
    (c95 : (¬P3) → (¬P6) → (¬P7) → (¬P12) → (¬P14) → False)
    (c96 : (¬P2) → (¬P3) → (¬P6) → (¬P12) → (¬P14) → False)
    (c97 : (¬P1) → (¬P4) → (¬P5) → (¬P12) → (¬P14) → False)
    (c98 : (¬P6) → (¬P9) → (¬P10) → (¬P11) → (¬P14) → False)
    (c99 : (¬P1) → (¬P9) → (¬P10) → (¬P11) → (¬P14) → False)
    (c100 : (¬P4) → (¬P6) → (¬P10) → (¬P11) → (¬P14) → False)
    (c101 : (¬P1) → (¬P3) → (¬P10) → (¬P11) → (¬P14) → False)
    (c102 : (¬P6) → (¬P8) → (¬P9) → (¬P10) → (¬P14) → False)
    (c103 : (¬P1) → (¬P8) → (¬P9) → (¬P10) → (¬P14) → False)
    (c104 : (¬P6) → (¬P7) → (¬P8) → (¬P10) → (¬P14) → False)
    (c105 : (¬P5) → (¬P6) → (¬P7) → (¬P10) → (¬P14) → False)
    (c106 : (¬P4) → (¬P5) → (¬P6) → (¬P10) → (¬P14) → False)
    (c107 : (¬P1) → (¬P2) → (¬P3) → (¬P10) → (¬P14) → False)
    (c108 : (¬P1) → (¬P5) → (¬P6) → (¬P7) → (¬P14) → False)
    (c109 : (¬P1) → (¬P3) → (¬P6) → (¬P7) → (¬P14) → False)
    (c110 : (¬P1) → (¬P4) → (¬P5) → (¬P6) → (¬P14) → False)
    (c111 : (¬P1) → (¬P2) → (¬P3) → (¬P6) → (¬P14) → False)
    (c112 : (¬P4) → (¬P9) → (¬P11) → (¬P12) → (¬P13) → False)
    (c113 : (¬P3) → (¬P9) → (¬P11) → (¬P12) → (¬P13) → False)
    (c114 : (¬P5) → (¬P8) → (¬P10) → (¬P12) → (¬P13) → False)
    (c115 : (¬P2) → (¬P8) → (¬P10) → (¬P12) → (¬P13) → False)
    (c116 : (¬P4) → (¬P6) → (¬P9) → (¬P12) → (¬P13) → False)
    (c117 : (¬P1) → (¬P3) → (¬P9) → (¬P12) → (¬P13) → False)
    (c118 : (¬P5) → (¬P7) → (¬P8) → (¬P12) → (¬P13) → False)
    (c119 : (¬P3) → (¬P5) → (¬P7) → (¬P12) → (¬P13) → False)
    (c120 : (¬P2) → (¬P4) → (¬P6) → (¬P12) → (¬P13) → False)
    (c121 : (¬P1) → (¬P3) → (¬P5) → (¬P12) → (¬P13) → False)
    (c122 : (¬P5) → (¬P9) → (¬P10) → (¬P11) → (¬P13) → False)
    (c123 : (¬P2) → (¬P9) → (¬P10) → (¬P11) → (¬P13) → False)
    (c124 : (¬P4) → (¬P5) → (¬P9) → (¬P11) → (¬P13) → False)
    (c125 : (¬P2) → (¬P3) → (¬P9) → (¬P11) → (¬P13) → False)
    (c126 : (¬P5) → (¬P8) → (¬P9) → (¬P10) → (¬P13) → False)
    (c127 : (¬P2) → (¬P8) → (¬P9) → (¬P10) → (¬P13) → False)
    (c128 : (¬P5) → (¬P7) → (¬P8) → (¬P9) → (¬P13) → False)
    (c129 : (¬P5) → (¬P6) → (¬P7) → (¬P9) → (¬P13) → False)
    (c130 : (¬P4) → (¬P5) → (¬P6) → (¬P9) → (¬P13) → False)
    (c131 : (¬P1) → (¬P2) → (¬P3) → (¬P9) → (¬P13) → False)
    (c132 : (¬P2) → (¬P5) → (¬P6) → (¬P7) → (¬P13) → False)
    (c133 : (¬P2) → (¬P3) → (¬P5) → (¬P7) → (¬P13) → False)
    (c134 : (¬P2) → (¬P4) → (¬P5) → (¬P6) → (¬P13) → False)
    (c135 : (¬P1) → (¬P2) → (¬P3) → (¬P5) → (¬P13) → False)
    (c136 : (¬P4) → (¬P8) → (¬P10) → (¬P11) → (¬P12) → False)
    (c137 : (¬P3) → (¬P8) → (¬P10) → (¬P11) → (¬P12) → False)
    (c138 : (¬P4) → (¬P8) → (¬P9) → (¬P11) → (¬P12) → False)
    (c139 : (¬P3) → (¬P8) → (¬P9) → (¬P11) → (¬P12) → False)
    (c140 : (¬P4) → (¬P5) → (¬P8) → (¬P10) → (¬P12) → False)
    (c141 : (¬P2) → (¬P3) → (¬P8) → (¬P10) → (¬P12) → False)
    (c142 : (¬P4) → (¬P6) → (¬P8) → (¬P9) → (¬P12) → False)
    (c143 : (¬P1) → (¬P3) → (¬P8) → (¬P9) → (¬P12) → False)
    (c144 : (¬P4) → (¬P6) → (¬P7) → (¬P8) → (¬P12) → False)
    (c145 : (¬P4) → (¬P5) → (¬P7) → (¬P8) → (¬P12) → False)
    (c146 : (¬P3) → (¬P4) → (¬P6) → (¬P7) → (¬P12) → False)
    (c147 : (¬P3) → (¬P4) → (¬P5) → (¬P7) → (¬P12) → False)
    (c148 : (¬P2) → (¬P3) → (¬P4) → (¬P6) → (¬P12) → False)
    (c149 : (¬P1) → (¬P3) → (¬P4) → (¬P5) → (¬P12) → False)
    (c150 : (¬P2) → (¬P6) → (¬P9) → (¬P10) → (¬P11) → False)
    (c151 : (¬P1) → (¬P5) → (¬P9) → (¬P10) → (¬P11) → False)
    (c152 : (¬P3) → (¬P7) → (¬P8) → (¬P10) → (¬P11) → False)
    (c153 : (¬P3) → (¬P5) → (¬P7) → (¬P10) → (¬P11) → False)
    (c154 : (¬P2) → (¬P4) → (¬P6) → (¬P10) → (¬P11) → False)
    (c155 : (¬P1) → (¬P3) → (¬P5) → (¬P10) → (¬P11) → False)
    (c156 : (¬P3) → (¬P7) → (¬P8) → (¬P9) → (¬P11) → False)
    (c157 : (¬P3) → (¬P6) → (¬P7) → (¬P9) → (¬P11) → False)
    (c158 : (¬P2) → (¬P3) → (¬P6) → (¬P9) → (¬P11) → False)
    (c159 : (¬P1) → (¬P4) → (¬P5) → (¬P9) → (¬P11) → False)
    (c160 : (¬P3) → (¬P4) → (¬P6) → (¬P7) → (¬P11) → False)
    (c161 : (¬P3) → (¬P4) → (¬P5) → (¬P7) → (¬P11) → False)
    (c162 : (¬P2) → (¬P3) → (¬P4) → (¬P6) → (¬P11) → False)
    (c163 : (¬P1) → (¬P3) → (¬P4) → (¬P5) → (¬P11) → False)
    (c164 : (¬P2) → (¬P6) → (¬P8) → (¬P9) → (¬P10) → False)
    (c165 : (¬P1) → (¬P5) → (¬P8) → (¬P9) → (¬P10) → False)
    (c166 : (¬P2) → (¬P6) → (¬P7) → (¬P8) → (¬P10) → False)
    (c167 : (¬P2) → (¬P3) → (¬P7) → (¬P8) → (¬P10) → False)
    (c168 : (¬P2) → (¬P5) → (¬P6) → (¬P7) → (¬P10) → False)
    (c169 : (¬P2) → (¬P3) → (¬P5) → (¬P7) → (¬P10) → False)
    (c170 : (¬P2) → (¬P4) → (¬P5) → (¬P6) → (¬P10) → False)
    (c171 : (¬P1) → (¬P2) → (¬P3) → (¬P5) → (¬P10) → False)
    (c172 : (¬P1) → (¬P5) → (¬P7) → (¬P8) → (¬P9) → False)
    (c173 : (¬P1) → (¬P3) → (¬P7) → (¬P8) → (¬P9) → False)
    (c174 : (¬P1) → (¬P5) → (¬P6) → (¬P7) → (¬P9) → False)
    (c175 : (¬P1) → (¬P3) → (¬P6) → (¬P7) → (¬P9) → False)
    (c176 : (¬P1) → (¬P4) → (¬P5) → (¬P6) → (¬P9) → False)
    (c177 : (¬P1) → (¬P2) → (¬P3) → (¬P6) → (¬P9) → False)
    : False := by
  classical
  by_cases v15 : P15
  ·
    by_cases v6 : P6
    ·
      by_cases v16 : P16
      ·
        by_cases v19 : P19
        ·
          have v9 : ¬P9 := (fun u => c56 v6 u v15 v19)
          have v13 : ¬P13 := (fun u => c64 v6 u v15 v19)
          by_cases v5 : P5
          ·
            by_cases v17 : P17
            ·
              by_cases v11 : P11
              ·
                have v20 : ¬P20 := (fun u => c62 v6 v11 v16 u)
                have v8 : ¬P8 := (fun u => c43 v5 u v17 v20)
                have v10 : ¬P10 := (fun u => c49 v5 u v15 v20)
                have v18 : P18 := Classical.byContradiction (fun u => c51 v5 v11 u v20)
                have v2 : ¬P2 := (fun u => c10 u v5 v15 v18)
                exact c127 v2 v8 v9 v10 v13
              ·
                by_cases v10 : P10
                ·
                  have v18 : ¬P18 := (fun u => c47 v5 v10 v15 u)
                  have v20 : P20 := Classical.byContradiction (fun u => c49 v5 v10 v15 u)
                  by_cases v12 : P12
                  ·
                    have v2 : ¬P2 := (fun u => c14 u v12 v18 v19)
                    have v3 : ¬P3 := (fun u => c27 u v12 v16 v18)
                    exact c125 v2 v3 v9 v11 v13
                  ·
                    have v4 : P4 := Classical.byContradiction (fun u => c112 u v9 v11 v12 v13)
                    have v3 : ¬P3 := (fun u => c21 u v4 v16 v18)
                    exact c113 v3 v9 v11 v12 v13
                ·
                  have v2 : P2 := Classical.byContradiction (fun u => c123 u v9 v10 v11 v13)
                  have v18 : ¬P18 := (fun u => c10 v2 v5 v15 u)
                  have v12 : ¬P12 := (fun u => c14 v2 u v18 v19)
                  have v4 : P4 := Classical.byContradiction (fun u => c112 u v9 v11 v12 v13)
                  have v3 : ¬P3 := (fun u => c21 u v4 v16 v18)
                  exact c113 v3 v9 v11 v12 v13
            ·
              have v10 : ¬P10 := (fun u => c45 v5 u v15 v17)
              have v14 : ¬P14 := (fun u => c53 v5 u v15 v17)
              by_cases v12 : P12
              ·
                have v1 : ¬P1 := (fun u => c5 u v12 v16 v17)
                have v3 : ¬P3 := (fun u => c25 u v12 v16 v17)
                have v7 : ¬P7 := (fun u => c74 u v12 v17 v19)
                have v11 : P11 := Classical.byContradiction (fun u => c99 v1 v9 v10 u v14)
                have v20 : ¬P20 := (fun u => c62 v6 v11 v16 u)
                have v18 : P18 := Classical.byContradiction (fun u => c51 v5 v11 u v20)
                have v2 : ¬P2 := (fun u => c10 u v5 v15 v18)
                exact c107 v1 v2 v3 v10 v14
              ·
                have v2 : P2 := Classical.byContradiction (fun u => c83 u v10 v12 v13 v14)
                have v18 : ¬P18 := (fun u => c10 v2 v5 v15 u)
                have v1 : P1 := Classical.byContradiction (fun u => c85 u v9 v12 v13 v14)
                by_cases v11 : P11
                ·
                  have v4 : ¬P4 := (fun u => c38 u v11 v16 v18)
                  have v20 : P20 := Classical.byContradiction (fun u => c51 v5 v11 v18 u)
                  exact c62 v6 v11 v16 v20
                ·
                  have v4 : P4 := Classical.byContradiction (fun u => c88 u v10 v11 v12 v14)
                  have v3 : ¬P3 := (fun u => c21 u v4 v16 v18)
                  exact c89 v3 v10 v11 v12 v14
          ·
            by_cases v12 : P12
            ·
              by_cases v11 : P11
              ·
                have v20 : ¬P20 := (fun u => c62 v6 v11 v16 u)
                have v8 : ¬P8 := (fun u => c55 v6 u v19 v20)
                have v18 : P18 := Classical.byContradiction (fun u => c81 v11 v12 v16 u)
                have v10 : P10 := Classical.byContradiction (fun u => c126 v5 v8 v9 u v13)
                have v7 : P7 := Classical.byContradiction (fun u => c128 v5 u v8 v9 v13)
                have v17 : ¬P17 := (fun u => c73 v7 v10 u v20)
                exact c74 v7 v12 v17 v19
              ·
                have v10 : P10 := Classical.byContradiction (fun u => c122 v5 v9 u v11 v13)
                have v4 : P4 := Classical.byContradiction (fun u => c124 u v5 v9 v11 v13)
                by_cases v17 : P17
                ·
                  by_cases v3 : P3
                  ·
                    have v18 : P18 := Classical.byContradiction (fun u => c21 v3 v4 v16 u)
                    have v20 : ¬P20 := (fun u => c36 v4 v10 v18 u)
                    have v8 : ¬P8 := (fun u => c55 v6 u v19 v20)
                    have v7 : ¬P7 := (fun u => c73 u v10 v17 v20)
                    exact c128 v5 v7 v8 v9 v13
                  ·
                    have v2 : P2 := Classical.byContradiction (fun u => c125 u v3 v9 v11 v13)
                    have v18 : P18 := Classical.byContradiction (fun u => c14 v2 v12 u v19)
                    have v20 : ¬P20 := (fun u => c36 v4 v10 v18 u)
                    have v8 : ¬P8 := (fun u => c55 v6 u v19 v20)
                    have v7 : ¬P7 := (fun u => c73 u v10 v17 v20)
                    exact c128 v5 v7 v8 v9 v13
                ·
                  have v1 : ¬P1 := (fun u => c3 u v10 v15 v17)
                  have v3 : ¬P3 := (fun u => c25 u v12 v16 v17)
                  have v7 : ¬P7 := (fun u => c74 u v12 v17 v19)
                  have v2 : P2 := Classical.byContradiction (fun u => c125 u v3 v9 v11 v13)
                  have v18 : P18 := Classical.byContradiction (fun u => c14 v2 v12 u v19)
                  have v20 : ¬P20 := (fun u => c36 v4 v10 v18 u)
                  have v8 : ¬P8 := (fun u => c55 v6 u v19 v20)
                  exact c128 v5 v7 v8 v9 v13
            ·
              by_cases v8 : P8
              ·
                have v20 : P20 := Classical.byContradiction (fun u => c55 v6 v8 v19 u)
                have v11 : ¬P11 := (fun u => c62 v6 u v16 v20)
                have v4 : P4 := Classical.byContradiction (fun u => c112 u v9 v11 v12 v13)
                have v3 : P3 := Classical.byContradiction (fun u => c113 u v9 v11 v12 v13)
                have v18 : P18 := Classical.byContradiction (fun u => c21 v3 v4 v16 u)
                have v17 : P17 := Classical.byContradiction (fun u => c22 v3 v8 u v19)
                have v10 : ¬P10 := (fun u => c36 v4 u v18 v20)
                exact c122 v5 v9 v10 v11 v13
              ·
                have v10 : P10 := Classical.byContradiction (fun u => c114 v5 v8 u v12 v13)
                have v7 : P7 := Classical.byContradiction (fun u => c118 v5 u v8 v12 v13)
                by_cases v1 : P1
                ·
                  have v17 : P17 := Classical.byContradiction (fun u => c3 v1 v10 v15 u)
                  have v20 : P20 := Classical.byContradiction (fun u => c73 v7 v10 v17 u)
                  have v11 : ¬P11 := (fun u => c62 v6 u v16 v20)
                  have v4 : P4 := Classical.byContradiction (fun u => c112 u v9 v11 v12 v13)
                  have v18 : ¬P18 := (fun u => c36 v4 v10 u v20)
                  have v3 : ¬P3 := (fun u => c21 u v4 v16 v18)
                  exact c113 v3 v9 v11 v12 v13
                ·
                  have v14 : P14 := Classical.byContradiction (fun u => c85 v1 v9 v12 v13 u)
                  have v3 : P3 := Classical.byContradiction (fun u => c117 v1 u v9 v12 v13)
                  have v17 : P17 := Classical.byContradiction (fun u => c33 v3 v14 v16 u)
                  have v20 : P20 := Classical.byContradiction (fun u => c73 v7 v10 v17 u)
                  have v11 : ¬P11 := (fun u => c62 v6 u v16 v20)
                  have v4 : P4 := Classical.byContradiction (fun u => c112 u v9 v11 v12 v13)
                  have v18 : P18 := Classical.byContradiction (fun u => c21 v3 v4 v16 u)
                  exact c36 v4 v10 v18 v20
        ·
          by_cases v12 : P12
          ·
            have v3 : ¬P3 := (fun u => c29 u v12 v16 v19)
            by_cases v20 : P20
            ·
              have v8 : ¬P8 := (fun u => c54 v6 u v19 v20)
              have v9 : ¬P9 := (fun u => c60 v6 u v15 v20)
              have v11 : ¬P11 := (fun u => c62 v6 u v16 v20)
              have v7 : P7 := Classical.byContradiction (fun u => c156 v3 u v8 v9 v11)
              have v17 : ¬P17 := (fun u => c75 v7 v12 u v19)
              have v1 : ¬P1 := (fun u => c5 u v12 v16 v17)
              have v10 : ¬P10 := (fun u => c72 v7 u v17 v20)
              have v14 : P14 := Classical.byContradiction (fun u => c99 v1 v9 v10 v11 u)
              have v5 : ¬P5 := (fun u => c53 u v14 v15 v17)
              exact c151 v1 v5 v9 v10 v11
            ·
              by_cases v10 : P10
              ·
                have v5 : ¬P5 := (fun u => c49 u v10 v15 v20)
                by_cases v17 : P17
                ·
                  have v7 : ¬P7 := (fun u => c73 u v10 v17 v20)
                  by_cases v18 : P18
                  ·
                    have v2 : ¬P2 := (fun u => c15 u v12 v18 v19)
                    have v13 : ¬P13 := (fun u => c78 v10 u v15 v18)
                    exact c133 v2 v3 v5 v7 v13
                  ·
                    have v4 : ¬P4 := (fun u => c37 u v10 v18 v20)
                    have v11 : ¬P11 := (fun u => c81 u v12 v16 v18)
                    exact c161 v3 v4 v5 v7 v11
                ·
                  have v1 : ¬P1 := (fun u => c3 u v10 v15 v17)
                  by_cases v18 : P18
                  ·
                    have v2 : ¬P2 := (fun u => c15 u v12 v18 v19)
                    have v13 : ¬P13 := (fun u => c78 v10 u v15 v18)
                    exact c135 v1 v2 v3 v5 v13
                  ·
                    have v4 : ¬P4 := (fun u => c37 u v10 v18 v20)
                    have v11 : ¬P11 := (fun u => c81 u v12 v16 v18)
                    exact c163 v1 v3 v4 v5 v11
              ·
                by_cases v5 : P5
                ·
                  by_cases v17 : P17
                  ·
                    have v8 : ¬P8 := (fun u => c43 v5 u v17 v20)
                    have v7 : ¬P7 := (fun u => c75 u v12 v17 v19)
                    have v11 : P11 := Classical.byContradiction (fun u => c152 v3 v7 v8 v10 u)
                    have v18 : P18 := Classical.byContradiction (fun u => c51 v5 v11 u v20)
                    have v2 : ¬P2 := (fun u => c10 u v5 v15 v18)
                    exact c167 v2 v3 v7 v8 v10
                  ·
                    have v1 : ¬P1 := (fun u => c5 u v12 v16 v17)
                    have v14 : ¬P14 := (fun u => c53 v5 u v15 v17)
                    have v11 : P11 := Classical.byContradiction (fun u => c101 v1 v3 v10 u v14)
                    have v18 : P18 := Classical.byContradiction (fun u => c51 v5 v11 u v20)
                    have v2 : ¬P2 := (fun u => c10 u v5 v15 v18)
                    exact c107 v1 v2 v3 v10 v14
                ·
                  by_cases v1 : P1
                  ·
                    have v17 : P17 := Classical.byContradiction (fun u => c5 v1 v12 v16 u)
                    have v7 : ¬P7 := (fun u => c75 u v12 v17 v19)
                    have v11 : P11 := Classical.byContradiction (fun u => c153 v3 v5 v7 v10 u)
                    have v18 : P18 := Classical.byContradiction (fun u => c81 v11 v12 v16 u)
                    have v2 : ¬P2 := (fun u => c15 u v12 v18 v19)
                    exact c169 v2 v3 v5 v7 v10
                  ·
                    have v11 : P11 := Classical.byContradiction (fun u => c155 v1 v3 v5 v10 u)
                    have v18 : P18 := Classical.byContradiction (fun u => c81 v11 v12 v16 u)
                    have v2 : ¬P2 := (fun u => c15 u v12 v18 v19)
                    exact c171 v1 v2 v3 v5 v10
          ·
            by_cases v10 : P10
            ·
              by_cases v20 : P20
              ·
                have v8 : ¬P8 := (fun u => c54 v6 u v19 v20)
                have v9 : ¬P9 := (fun u => c60 v6 u v15 v20)
                have v11 : ¬P11 := (fun u => c62 v6 u v16 v20)
                have v4 : P4 := Classical.byContradiction (fun u => c138 u v8 v9 v11 v12)
                have v18 : ¬P18 := (fun u => c36 v4 v10 u v20)
                have v3 : ¬P3 := (fun u => c21 u v4 v16 v18)
                exact c139 v3 v8 v9 v11 v12
              ·
                have v5 : ¬P5 := (fun u => c49 u v10 v15 v20)
                by_cases v3 : P3
                ·
                  by_cases v17 : P17
                  ·
                    have v8 : ¬P8 := (fun u => c23 v3 u v17 v19)
                    have v7 : ¬P7 := (fun u => c73 u v10 v17 v20)
                    have v13 : P13 := Classical.byContradiction (fun u => c118 v5 v7 v8 v12 u)
                    have v18 : ¬P18 := (fun u => c31 v3 v13 u v19)
                    have v4 : ¬P4 := (fun u => c21 v3 u v16 v18)
                    exact c145 v4 v5 v7 v8 v12
                  ·
                    have v1 : ¬P1 := (fun u => c3 u v10 v15 v17)
                    have v14 : ¬P14 := (fun u => c33 v3 u v16 v17)
                    have v13 : P13 := Classical.byContradiction (fun u => c87 v1 v5 v12 u v14)
                    have v18 : ¬P18 := (fun u => c31 v3 v13 u v19)
                    have v4 : ¬P4 := (fun u => c21 v3 u v16 v18)
                    exact c97 v1 v4 v5 v12 v14
                ·
                  by_cases v1 : P1
                  ·
                    have v17 : P17 := Classical.byContradiction (fun u => c3 v1 v10 v15 u)
                    have v7 : ¬P7 := (fun u => c73 u v10 v17 v20)
                    have v13 : P13 := Classical.byContradiction (fun u => c119 v3 v5 v7 v12 u)
                    have v18 : ¬P18 := (fun u => c78 v10 v13 v15 u)
                    have v4 : ¬P4 := (fun u => c37 u v10 v18 v20)
                    exact c147 v3 v4 v5 v7 v12
                  ·
                    have v13 : P13 := Classical.byContradiction (fun u => c121 v1 v3 v5 v12 u)
                    have v18 : ¬P18 := (fun u => c78 v10 v13 v15 u)
                    have v4 : ¬P4 := (fun u => c37 u v10 v18 v20)
                    exact c149 v1 v3 v4 v5 v12
            ·
              by_cases v8 : P8
              ·
                have v20 : ¬P20 := (fun u => c54 v6 v8 v19 u)
                by_cases v5 : P5
                ·
                  have v17 : ¬P17 := (fun u => c43 v5 v8 u v20)
                  have v14 : ¬P14 := (fun u => c53 v5 u v15 v17)
                  by_cases v11 : P11
                  ·
                    have v18 : P18 := Classical.byContradiction (fun u => c51 v5 v11 u v20)
                    have v2 : ¬P2 := (fun u => c10 u v5 v15 v18)
                    have v13 : P13 := Classical.byContradiction (fun u => c83 v2 v10 v12 u v14)
                    have v3 : ¬P3 := (fun u => c31 u v13 v18 v19)
                    exact c91 v2 v3 v10 v12 v14
                  ·
                    have v4 : P4 := Classical.byContradiction (fun u => c88 u v10 v11 v12 v14)
                    have v3 : P3 := Classical.byContradiction (fun u => c89 u v10 v11 v12 v14)
                    have v18 : P18 := Classical.byContradiction (fun u => c21 v3 v4 v16 u)
                    have v2 : ¬P2 := (fun u => c10 u v5 v15 v18)
                    have v13 : ¬P13 := (fun u => c31 v3 u v18 v19)
                    exact c83 v2 v10 v12 v13 v14
                ·
                  by_cases v3 : P3
                  ·
                    have v17 : ¬P17 := (fun u => c23 v3 v8 u v19)
                    have v14 : ¬P14 := (fun u => c33 v3 u v16 v17)
                    have v13 : P13 := Classical.byContradiction (fun u => c82 v5 v10 v12 u v14)
                    have v18 : ¬P18 := (fun u => c31 v3 v13 u v19)
                    have v4 : ¬P4 := (fun u => c21 v3 u v16 v18)
                    exact c90 v4 v5 v10 v12 v14
                  ·
                    by_cases v1 : P1
                    ·
                      by_cases v7 : P7
                      ·
                        have v17 : ¬P17 := (fun u => c67 v7 v8 u v19)
                        have v14 : ¬P14 := (fun u => c9 v1 u v15 v17)
                        have v13 : P13 := Classical.byContradiction (fun u => c82 v5 v10 v12 u v14)
                        have v11 : P11 := Classical.byContradiction (fun u => c89 v3 v10 u v12 v14)
                        have v4 : P4 := Classical.byContradiction (fun u => c90 u v5 v10 v12 v14)
                        have v18 : P18 := Classical.byContradiction (fun u => c38 v4 v11 v16 u)
                        have v2 : ¬P2 := (fun u => c16 u v13 v15 v18)
                        exact c91 v2 v3 v10 v12 v14
                      ·
                        have v13 : P13 := Classical.byContradiction (fun u => c119 v3 v5 v7 v12 u)
                        have v4 : P4 := Classical.byContradiction (fun u => c147 v3 u v5 v7 v12)
                        have v11 : P11 := Classical.byContradiction (fun u => c153 v3 v5 v7 v10 u)
                        have v18 : P18 := Classical.byContradiction (fun u => c38 v4 v11 v16 u)
                        have v2 : ¬P2 := (fun u => c16 u v13 v15 v18)
                        exact c169 v2 v3 v5 v7 v10
                    ·
                      have v13 : P13 := Classical.byContradiction (fun u => c121 v1 v3 v5 v12 u)
                      have v4 : P4 := Classical.byContradiction (fun u => c149 v1 v3 u v5 v12)
                      have v11 : P11 := Classical.byContradiction (fun u => c155 v1 v3 v5 v10 u)
                      have v18 : P18 := Classical.byContradiction (fun u => c38 v4 v11 v16 u)
                      have v2 : ¬P2 := (fun u => c16 u v13 v15 v18)
                      exact c171 v1 v2 v3 v5 v10
              ·
                by_cases v5 : P5
                ·
                  by_cases v11 : P11
                  ·
                    have v20 : ¬P20 := (fun u => c62 v6 v11 v16 u)
                    have v18 : P18 := Classical.byContradiction (fun u => c51 v5 v11 u v20)
                    have v2 : ¬P2 := (fun u => c10 u v5 v15 v18)
                    have v13 : P13 := Classical.byContradiction (fun u => c115 v2 v8 v10 v12 u)
                    have v3 : ¬P3 := (fun u => c31 u v13 v18 v19)
                    exact c141 v2 v3 v8 v10 v12
                  ·
                    have v4 : P4 := Classical.byContradiction (fun u => c136 u v8 v10 v11 v12)
                    have v3 : P3 := Classical.byContradiction (fun u => c137 u v8 v10 v11 v12)
                    have v18 : P18 := Classical.byContradiction (fun u => c21 v3 v4 v16 u)
                    have v2 : ¬P2 := (fun u => c10 u v5 v15 v18)
                    have v13 : ¬P13 := (fun u => c31 v3 u v18 v19)
                    exact c115 v2 v8 v10 v12 v13
                ·
                  have v13 : P13 := Classical.byContradiction (fun u => c114 v5 v8 v10 v12 u)
                  have v4 : P4 := Classical.byContradiction (fun u => c140 u v5 v8 v10 v12)
                  by_cases v3 : P3
                  ·
                    have v18 : P18 := Classical.byContradiction (fun u => c21 v3 v4 v16 u)
                    exact c31 v3 v13 v18 v19
                  ·
                    have v11 : P11 := Classical.byContradiction (fun u => c137 v3 v8 v10 u v12)
                    have v18 : P18 := Classical.byContradiction (fun u => c38 v4 v11 v16 u)
                    have v2 : ¬P2 := (fun u => c16 u v13 v15 v18)
                    exact c141 v2 v3 v8 v10 v12
      ·
        have v1 : ¬P1 := (fun u => c1 u v6 v15 v16)
        have v9 : ¬P9 := (fun u => c58 v6 u v15 v16)
        by_cases v5 : P5
        ·
          by_cases v3 : P3
          ·
            by_cases v18 : P18
            ·
              have v2 : ¬P2 := (fun u => c10 u v5 v15 v18)
              have v4 : ¬P4 := (fun u => c20 v3 u v16 v18)
              have v12 : ¬P12 := (fun u => c26 v3 u v16 v18)
              have v10 : ¬P10 := (fun u => c47 v5 u v15 v18)
              by_cases v8 : P8
              ·
                by_cases v17 : P17
                ·
                  have v19 : P19 := Classical.byContradiction (fun u => c23 v3 v8 v17 u)
                  have v14 : ¬P14 := (fun u => c32 v3 u v16 v17)
                  have v20 : P20 := Classical.byContradiction (fun u => c43 v5 v8 v17 u)
                  have v11 : ¬P11 := (fun u => c50 v5 u v18 v20)
                  exact c88 v4 v10 v11 v12 v14
                ·
                  have v19 : ¬P19 := (fun u => c22 v3 v8 v17 u)
                  have v13 : ¬P13 := (fun u => c31 v3 u v18 v19)
                  have v20 : ¬P20 := (fun u => c42 v5 v8 v17 u)
                  have v14 : ¬P14 := (fun u => c53 v5 u v15 v17)
                  exact c83 v2 v10 v12 v13 v14
              ·
                have v14 : P14 := Classical.byContradiction (fun u => c93 v1 v8 v9 v12 u)
                have v17 : ¬P17 := (fun u => c32 v3 v14 v16 u)
                exact c53 v5 v14 v15 v17
            ·
              by_cases v17 : P17
              ·
                have v12 : ¬P12 := (fun u => c24 v3 u v16 v17)
                have v14 : ¬P14 := (fun u => c32 v3 u v16 v17)
                have v13 : P13 := Classical.byContradiction (fun u => c85 v1 v9 v12 u v14)
                have v19 : ¬P19 := (fun u => c30 v3 v13 v18 u)
                have v8 : ¬P8 := (fun u => c23 v3 u v17 v19)
                exact c93 v1 v8 v9 v12 v14
              ·
                have v10 : ¬P10 := (fun u => c45 v5 u v15 v17)
                have v14 : ¬P14 := (fun u => c53 v5 u v15 v17)
                have v11 : P11 := Classical.byContradiction (fun u => c99 v1 v9 v10 u v14)
                have v20 : P20 := Classical.byContradiction (fun u => c51 v5 v11 v18 u)
                have v8 : ¬P8 := (fun u => c42 v5 u v17 v20)
                exact c103 v1 v8 v9 v10 v14
          ·
            by_cases v10 : P10
            ·
              have v17 : P17 := Classical.byContradiction (fun u => c45 v5 v10 v15 u)
              have v18 : ¬P18 := (fun u => c47 v5 v10 v15 u)
              have v20 : P20 := Classical.byContradiction (fun u => c49 v5 v10 v15 u)
              by_cases v12 : P12
              ·
                by_cases v19 : P19
                ·
                  have v2 : ¬P2 := (fun u => c14 u v12 v18 v19)
                  have v13 : ¬P13 := (fun u => c64 v6 u v15 v19)
                  exact c131 v1 v2 v3 v9 v13
                ·
                  have v8 : ¬P8 := (fun u => c54 v6 u v19 v20)
                  have v7 : ¬P7 := (fun u => c75 u v12 v17 v19)
                  exact c173 v1 v3 v7 v8 v9
              ·
                have v13 : P13 := Classical.byContradiction (fun u => c117 v1 v3 v9 v12 u)
                have v19 : ¬P19 := (fun u => c64 v6 v13 v15 u)
                have v8 : ¬P8 := (fun u => c54 v6 u v19 v20)
                exact c143 v1 v3 v8 v9 v12
            ·
              by_cases v8 : P8
              ·
                by_cases v11 : P11
                ·
                  have v20 : P20 := Classical.byContradiction (fun u => c63 v6 v11 v16 u)
                  have v17 : P17 := Classical.byContradiction (fun u => c42 v5 v8 u v20)
                  have v18 : ¬P18 := (fun u => c50 v5 v11 u v20)
                  have v19 : P19 := Classical.byContradiction (fun u => c54 v6 v8 u v20)
                  have v13 : ¬P13 := (fun u => c64 v6 u v15 v19)
                  have v12 : P12 := Classical.byContradiction (fun u => c117 v1 v3 v9 u v13)
                  have v2 : ¬P2 := (fun u => c14 u v12 v18 v19)
                  exact c131 v1 v2 v3 v9 v13
                ·
                  have v14 : P14 := Classical.byContradiction (fun u => c99 v1 v9 v10 v11 u)
                  have v17 : P17 := Classical.byContradiction (fun u => c53 v5 v14 v15 u)
                  have v20 : P20 := Classical.byContradiction (fun u => c43 v5 v8 v17 u)
                  have v19 : P19 := Classical.byContradiction (fun u => c54 v6 v8 u v20)
                  have v13 : ¬P13 := (fun u => c64 v6 u v15 v19)
                  have v12 : P12 := Classical.byContradiction (fun u => c113 v3 v9 v11 u v13)
                  have v2 : P2 := Classical.byContradiction (fun u => c123 u v9 v10 v11 v13)
                  have v18 : ¬P18 := (fun u => c10 v2 v5 v15 u)
                  exact c14 v2 v12 v18 v19
              ·
                have v14 : P14 := Classical.byContradiction (fun u => c103 v1 v8 v9 v10 u)
                have v17 : P17 := Classical.byContradiction (fun u => c53 v5 v14 v15 u)
                have v12 : P12 := Classical.byContradiction (fun u => c143 v1 v3 v8 v9 u)
                have v7 : P7 := Classical.byContradiction (fun u => c173 v1 v3 u v8 v9)
                have v19 : P19 := Classical.byContradiction (fun u => c75 v7 v12 v17 u)
                have v13 : ¬P13 := (fun u => c64 v6 u v15 v19)
                have v2 : P2 := Classical.byContradiction (fun u => c127 u v8 v9 v10 v13)
                have v18 : ¬P18 := (fun u => c10 v2 v5 v15 u)
                exact c14 v2 v12 v18 v19
        ·
          by_cases v3 : P3
          ·
            by_cases v12 : P12
            ·
              have v17 : ¬P17 := (fun u => c24 v3 v12 v16 u)
              have v18 : ¬P18 := (fun u => c26 v3 v12 v16 u)
              have v19 : ¬P19 := (fun u => c28 v3 v12 v16 u)
              by_cases v10 : P10
              ·
                by_cases v20 : P20
                ·
                  have v8 : ¬P8 := (fun u => c54 v6 u v19 v20)
                  have v7 : ¬P7 := (fun u => c72 u v10 v17 v20)
                  exact c172 v1 v5 v7 v8 v9
                ·
                  have v4 : ¬P4 := (fun u => c37 u v10 v18 v20)
                  have v11 : ¬P11 := (fun u => c63 v6 u v16 v20)
                  exact c159 v1 v4 v5 v9 v11
              ·
                have v11 : P11 := Classical.byContradiction (fun u => c151 v1 v5 v9 v10 u)
                have v20 : P20 := Classical.byContradiction (fun u => c63 v6 v11 v16 u)
                have v8 : ¬P8 := (fun u => c54 v6 u v19 v20)
                exact c165 v1 v5 v8 v9 v10
            ·
              by_cases v8 : P8
              ·
                by_cases v13 : P13
                ·
                  have v19 : ¬P19 := (fun u => c64 v6 v13 v15 u)
                  have v17 : ¬P17 := (fun u => c23 v3 v8 u v19)
                  have v18 : ¬P18 := (fun u => c31 v3 v13 u v19)
                  have v20 : ¬P20 := (fun u => c54 v6 v8 v19 u)
                  have v11 : ¬P11 := (fun u => c63 v6 u v16 v20)
                  have v10 : P10 := Classical.byContradiction (fun u => c151 v1 v5 v9 u v11)
                  have v4 : ¬P4 := (fun u => c37 u v10 v18 v20)
                  exact c159 v1 v4 v5 v9 v11
                ·
                  have v14 : P14 := Classical.byContradiction (fun u => c85 v1 v9 v12 v13 u)
                  have v17 : ¬P17 := (fun u => c32 v3 v14 v16 u)
                  have v19 : ¬P19 := (fun u => c22 v3 v8 v17 u)
                  have v20 : ¬P20 := (fun u => c54 v6 v8 v19 u)
                  have v11 : ¬P11 := (fun u => c63 v6 u v16 v20)
                  have v4 : P4 := Classical.byContradiction (fun u => c112 u v9 v11 v12 v13)
                  have v18 : ¬P18 := (fun u => c20 v3 v4 v16 u)
                  have v10 : ¬P10 := (fun u => c37 v4 u v18 v20)
                  exact c122 v5 v9 v10 v11 v13
              ·
                have v14 : P14 := Classical.byContradiction (fun u => c93 v1 v8 v9 v12 u)
                have v17 : ¬P17 := (fun u => c32 v3 v14 v16 u)
                have v10 : P10 := Classical.byContradiction (fun u => c165 v1 v5 v8 v9 u)
                have v7 : P7 := Classical.byContradiction (fun u => c172 v1 v5 u v8 v9)
                have v20 : ¬P20 := (fun u => c72 v7 v10 v17 u)
                have v11 : ¬P11 := (fun u => c63 v6 u v16 v20)
                have v4 : P4 := Classical.byContradiction (fun u => c138 u v8 v9 v11 v12)
                have v18 : ¬P18 := (fun u => c20 v3 v4 v16 u)
                exact c37 v4 v10 v18 v20
          ·
            by_cases v13 : P13
            ·
              have v19 : ¬P19 := (fun u => c64 v6 v13 v15 u)
              by_cases v10 : P10
              ·
                have v18 : ¬P18 := (fun u => c78 v10 v13 v15 u)
                by_cases v8 : P8
                ·
                  have v20 : ¬P20 := (fun u => c54 v6 v8 v19 u)
                  have v4 : ¬P4 := (fun u => c37 u v10 v18 v20)
                  have v11 : ¬P11 := (fun u => c63 v6 u v16 v20)
                  exact c159 v1 v4 v5 v9 v11
                ·
                  have v12 : P12 := Classical.byContradiction (fun u => c143 v1 v3 v8 v9 u)
                  have v7 : P7 := Classical.byContradiction (fun u => c172 v1 v5 u v8 v9)
                  have v17 : ¬P17 := (fun u => c75 v7 v12 u v19)
                  have v20 : ¬P20 := (fun u => c72 v7 v10 v17 u)
                  have v4 : ¬P4 := (fun u => c37 u v10 v18 v20)
                  have v11 : ¬P11 := (fun u => c63 v6 u v16 v20)
                  exact c159 v1 v4 v5 v9 v11
              ·
                have v11 : P11 := Classical.byContradiction (fun u => c151 v1 v5 v9 v10 u)
                have v20 : P20 := Classical.byContradiction (fun u => c63 v6 v11 v16 u)
                have v8 : ¬P8 := (fun u => c54 v6 u v19 v20)
                exact c165 v1 v5 v8 v9 v10
            ·
              have v12 : P12 := Classical.byContradiction (fun u => c117 v1 v3 v9 u v13)
              have v2 : P2 := Classical.byContradiction (fun u => c131 v1 u v3 v9 v13)
              by_cases v11 : P11
              ·
                have v20 : P20 := Classical.byContradiction (fun u => c63 v6 v11 v16 u)
                have v18 : ¬P18 := (fun u => c80 v11 v12 v16 u)
                have v19 : ¬P19 := (fun u => c14 v2 v12 v18 u)
                have v8 : ¬P8 := (fun u => c54 v6 u v19 v20)
                have v10 : P10 := Classical.byContradiction (fun u => c126 v5 v8 v9 u v13)
                have v7 : P7 := Classical.byContradiction (fun u => c128 v5 u v8 v9 v13)
                have v17 : P17 := Classical.byContradiction (fun u => c72 v7 v10 u v20)
                exact c75 v7 v12 v17 v19
              ·
                have v10 : P10 := Classical.byContradiction (fun u => c122 v5 v9 u v11 v13)
                have v4 : P4 := Classical.byContradiction (fun u => c124 u v5 v9 v11 v13)
                by_cases v7 : P7
                ·
                  by_cases v19 : P19
                  ·
                    have v18 : P18 := Classical.byContradiction (fun u => c14 v2 v12 u v19)
                    have v20 : ¬P20 := (fun u => c36 v4 v10 v18 u)
                    have v8 : ¬P8 := (fun u => c55 v6 u v19 v20)
                    have v17 : ¬P17 := (fun u => c73 v7 v10 u v20)
                    exact c74 v7 v12 v17 v19
                  ·
                    have v18 : ¬P18 := (fun u => c15 v2 v12 u v19)
                    have v20 : P20 := Classical.byContradiction (fun u => c37 v4 v10 v18 u)
                    have v8 : ¬P8 := (fun u => c54 v6 u v19 v20)
                    have v17 : P17 := Classical.byContradiction (fun u => c72 v7 v10 u v20)
                    exact c75 v7 v12 v17 v19
                ·
                  have v8 : P8 := Classical.byContradiction (fun u => c128 v5 v7 u v9 v13)
                  by_cases v18 : P18
                  ·
                    have v19 : P19 := Classical.byContradiction (fun u => c15 v2 v12 v18 u)
                    have v20 : ¬P20 := (fun u => c36 v4 v10 v18 u)
                    exact c55 v6 v8 v19 v20
                  ·
                    have v19 : ¬P19 := (fun u => c14 v2 v12 v18 u)
                    have v20 : P20 := Classical.byContradiction (fun u => c37 v4 v10 v18 u)
                    exact c54 v6 v8 v19 v20
    ·
      by_cases v10 : P10
      ·
        by_cases v5 : P5
        ·
          have v17 : P17 := Classical.byContradiction (fun u => c45 v5 v10 v15 u)
          have v18 : ¬P18 := (fun u => c47 v5 v10 v15 u)
          have v20 : P20 := Classical.byContradiction (fun u => c49 v5 v10 v15 u)
          by_cases v12 : P12
          ·
            by_cases v16 : P16
            ·
              have v3 : ¬P3 := (fun u => c27 u v12 v16 v18)
              have v11 : ¬P11 := (fun u => c81 u v12 v16 v18)
              by_cases v9 : P9
              ·
                have v4 : ¬P4 := (fun u => c34 u v9 v16 v20)
                have v7 : P7 := Classical.byContradiction (fun u => c160 v3 v4 v6 u v11)
                have v19 : P19 := Classical.byContradiction (fun u => c70 v7 v9 u v20)
                have v2 : ¬P2 := (fun u => c12 u v9 v15 v19)
                exact c162 v2 v3 v4 v6 v11
              ·
                have v7 : P7 := Classical.byContradiction (fun u => c157 v3 v6 u v9 v11)
                have v19 : P19 := Classical.byContradiction (fun u => c75 v7 v12 v17 u)
                have v2 : ¬P2 := (fun u => c14 u v12 v18 v19)
                exact c158 v2 v3 v6 v9 v11
            ·
              have v1 : ¬P1 := (fun u => c4 u v12 v16 v17)
              have v3 : ¬P3 := (fun u => c24 u v12 v16 v17)
              by_cases v9 : P9
              ·
                have v14 : ¬P14 := (fun u => c77 v9 u v15 v16)
                have v7 : P7 := Classical.byContradiction (fun u => c109 v1 v3 v6 u v14)
                have v19 : P19 := Classical.byContradiction (fun u => c70 v7 v9 u v20)
                have v2 : ¬P2 := (fun u => c12 u v9 v15 v19)
                exact c111 v1 v2 v3 v6 v14
              ·
                have v7 : P7 := Classical.byContradiction (fun u => c175 v1 v3 v6 u v9)
                have v19 : P19 := Classical.byContradiction (fun u => c75 v7 v12 v17 u)
                have v2 : ¬P2 := (fun u => c14 u v12 v18 v19)
                exact c177 v1 v2 v3 v6 v9
          ·
            by_cases v9 : P9
            ·
              by_cases v3 : P3
              ·
                by_cases v16 : P16
                ·
                  have v4 : ¬P4 := (fun u => c21 v3 u v16 v18)
                  by_cases v19 : P19
                  ·
                    have v2 : ¬P2 := (fun u => c12 u v9 v15 v19)
                    have v13 : ¬P13 := (fun u => c30 v3 u v18 v19)
                    exact c120 v2 v4 v6 v12 v13
                  ·
                    have v8 : ¬P8 := (fun u => c23 v3 u v17 v19)
                    have v7 : ¬P7 := (fun u => c70 u v9 v19 v20)
                    exact c144 v4 v6 v7 v8 v12
                ·
                  have v14 : ¬P14 := (fun u => c32 v3 u v16 v17)
                  by_cases v19 : P19
                  ·
                    have v2 : ¬P2 := (fun u => c12 u v9 v15 v19)
                    have v13 : ¬P13 := (fun u => c30 v3 u v18 v19)
                    exact c86 v2 v6 v12 v13 v14
                  ·
                    have v8 : ¬P8 := (fun u => c23 v3 u v17 v19)
                    have v7 : ¬P7 := (fun u => c70 u v9 v19 v20)
                    exact c94 v6 v7 v8 v12 v14
              ·
                by_cases v4 : P4
                ·
                  have v16 : ¬P16 := (fun u => c34 v4 v9 u v20)
                  have v14 : ¬P14 := (fun u => c77 v9 u v15 v16)
                  have v7 : P7 := Classical.byContradiction (fun u => c95 v3 v6 u v12 v14)
                  have v19 : P19 := Classical.byContradiction (fun u => c70 v7 v9 u v20)
                  have v2 : ¬P2 := (fun u => c12 u v9 v15 v19)
                  exact c96 v2 v3 v6 v12 v14
                ·
                  have v7 : P7 := Classical.byContradiction (fun u => c146 v3 v4 v6 u v12)
                  have v19 : P19 := Classical.byContradiction (fun u => c70 v7 v9 u v20)
                  have v2 : ¬P2 := (fun u => c12 u v9 v15 v19)
                  exact c148 v2 v3 v4 v6 v12
            ·
              by_cases v3 : P3
              ·
                by_cases v4 : P4
                ·
                  have v16 : ¬P16 := (fun u => c21 v3 v4 u v18)
                  have v14 : ¬P14 := (fun u => c32 v3 u v16 v17)
                  have v13 : P13 := Classical.byContradiction (fun u => c84 v6 v9 v12 u v14)
                  have v19 : ¬P19 := (fun u => c30 v3 v13 v18 u)
                  have v8 : ¬P8 := (fun u => c23 v3 u v17 v19)
                  exact c92 v6 v8 v9 v12 v14
                ·
                  have v13 : P13 := Classical.byContradiction (fun u => c116 v4 v6 v9 v12 u)
                  have v19 : ¬P19 := (fun u => c30 v3 v13 v18 u)
                  have v8 : ¬P8 := (fun u => c23 v3 u v17 v19)
                  exact c142 v4 v6 v8 v9 v12
              ·
                by_cases v4 : P4
                ·
                  by_cases v1 : P1
                  ·
                    by_cases v11 : P11
                    ·
                      have v16 : ¬P16 := (fun u => c38 v4 v11 u v18)
                      have v14 : ¬P14 := (fun u => c7 v1 u v15 v16)
                      have v13 : P13 := Classical.byContradiction (fun u => c84 v6 v9 v12 u v14)
                      have v8 : P8 := Classical.byContradiction (fun u => c92 v6 u v9 v12 v14)
                      have v7 : P7 := Classical.byContradiction (fun u => c95 v3 v6 u v12 v14)
                      have v19 : P19 := Classical.byContradiction (fun u => c67 v7 v8 v17 u)
                      have v2 : ¬P2 := (fun u => c18 u v13 v15 v19)
                      exact c96 v2 v3 v6 v12 v14
                    ·
                      have v13 : P13 := Classical.byContradiction (fun u => c113 v3 v9 v11 v12 u)
                      have v8 : P8 := Classical.byContradiction (fun u => c139 v3 u v9 v11 v12)
                      have v7 : P7 := Classical.byContradiction (fun u => c157 v3 v6 u v9 v11)
                      have v19 : P19 := Classical.byContradiction (fun u => c67 v7 v8 v17 u)
                      have v2 : ¬P2 := (fun u => c18 u v13 v15 v19)
                      exact c158 v2 v3 v6 v9 v11
                  ·
                    have v13 : P13 := Classical.byContradiction (fun u => c117 v1 v3 v9 v12 u)
                    have v8 : P8 := Classical.byContradiction (fun u => c143 v1 v3 u v9 v12)
                    have v7 : P7 := Classical.byContradiction (fun u => c175 v1 v3 v6 u v9)
                    have v19 : P19 := Classical.byContradiction (fun u => c67 v7 v8 v17 u)
                    have v2 : ¬P2 := (fun u => c18 u v13 v15 v19)
                    exact c177 v1 v2 v3 v6 v9
                ·
                  have v13 : P13 := Classical.byContradiction (fun u => c116 v4 v6 v9 v12 u)
                  have v8 : P8 := Classical.byContradiction (fun u => c142 v4 v6 u v9 v12)
                  have v7 : P7 := Classical.byContradiction (fun u => c146 v3 v4 v6 u v12)
                  have v19 : P19 := Classical.byContradiction (fun u => c67 v7 v8 v17 u)
                  have v2 : ¬P2 := (fun u => c18 u v13 v15 v19)
                  exact c148 v2 v3 v4 v6 v12
        ·
          by_cases v12 : P12
          ·
            by_cases v16 : P16
            ·
              by_cases v3 : P3
              ·
                have v17 : P17 := Classical.byContradiction (fun u => c25 v3 v12 v16 u)
                have v18 : P18 := Classical.byContradiction (fun u => c27 v3 v12 v16 u)
                have v19 : P19 := Classical.byContradiction (fun u => c29 v3 v12 v16 u)
                have v13 : ¬P13 := (fun u => c78 v10 u v15 v18)
                by_cases v9 : P9
                ·
                  have v2 : ¬P2 := (fun u => c12 u v9 v15 v19)
                  have v7 : P7 := Classical.byContradiction (fun u => c132 v2 v5 v6 u v13)
                  have v20 : P20 := Classical.byContradiction (fun u => c71 v7 v9 v19 u)
                  have v4 : ¬P4 := (fun u => c34 u v9 v16 v20)
                  exact c134 v2 v4 v5 v6 v13
                ·
                  have v7 : P7 := Classical.byContradiction (fun u => c129 v5 v6 u v9 v13)
                  have v20 : P20 := Classical.byContradiction (fun u => c73 v7 v10 v17 u)
                  have v4 : ¬P4 := (fun u => c36 u v10 v18 v20)
                  exact c130 v4 v5 v6 v9 v13
              ·
                by_cases v7 : P7
                ·
                  by_cases v17 : P17
                  ·
                    have v20 : P20 := Classical.byContradiction (fun u => c73 v7 v10 v17 u)
                    have v19 : P19 := Classical.byContradiction (fun u => c75 v7 v12 v17 u)
                    by_cases v2 : P2
                    ·
                      have v9 : ¬P9 := (fun u => c12 v2 u v15 v19)
                      have v18 : P18 := Classical.byContradiction (fun u => c14 v2 v12 u v19)
                      have v13 : ¬P13 := (fun u => c16 v2 u v15 v18)
                      have v4 : ¬P4 := (fun u => c36 u v10 v18 v20)
                      exact c130 v4 v5 v6 v9 v13
                    ·
                      by_cases v4 : P4
                      ·
                        have v9 : ¬P9 := (fun u => c34 v4 u v16 v20)
                        have v18 : ¬P18 := (fun u => c36 v4 v10 u v20)
                        have v11 : ¬P11 := (fun u => c38 v4 u v16 v18)
                        exact c158 v2 v3 v6 v9 v11
                      ·
                        have v13 : P13 := Classical.byContradiction (fun u => c134 v2 v4 v5 v6 u)
                        have v18 : ¬P18 := (fun u => c78 v10 v13 v15 u)
                        have v11 : ¬P11 := (fun u => c81 u v12 v16 v18)
                        exact c162 v2 v3 v4 v6 v11
                  ·
                    have v1 : ¬P1 := (fun u => c3 u v10 v15 v17)
                    have v20 : ¬P20 := (fun u => c72 v7 v10 v17 u)
                    have v19 : ¬P19 := (fun u => c74 v7 v12 v17 u)
                    by_cases v2 : P2
                    ·
                      have v18 : ¬P18 := (fun u => c15 v2 v12 u v19)
                      have v4 : ¬P4 := (fun u => c37 u v10 v18 v20)
                      have v11 : ¬P11 := (fun u => c81 u v12 v16 v18)
                      exact c163 v1 v3 v4 v5 v11
                    ·
                      have v14 : P14 := Classical.byContradiction (fun u => c111 v1 v2 v3 v6 u)
                      have v13 : P13 := Classical.byContradiction (fun u => c135 v1 v2 v3 v5 u)
                      have v18 : ¬P18 := (fun u => c78 v10 v13 v15 u)
                      have v4 : ¬P4 := (fun u => c37 u v10 v18 v20)
                      have v11 : ¬P11 := (fun u => c81 u v12 v16 v18)
                      exact c162 v2 v3 v4 v6 v11
                ·
                  by_cases v1 : P1
                  ·
                    have v17 : P17 := Classical.byContradiction (fun u => c3 v1 v10 v15 u)
                    by_cases v13 : P13
                    ·
                      have v18 : ¬P18 := (fun u => c78 v10 v13 v15 u)
                      have v11 : ¬P11 := (fun u => c81 u v12 v16 v18)
                      have v9 : P9 := Classical.byContradiction (fun u => c157 v3 v6 v7 u v11)
                      have v4 : P4 := Classical.byContradiction (fun u => c160 v3 u v6 v7 v11)
                      have v20 : ¬P20 := (fun u => c34 v4 v9 v16 u)
                      exact c37 v4 v10 v18 v20
                    ·
                      have v9 : P9 := Classical.byContradiction (fun u => c129 v5 v6 v7 u v13)
                      have v2 : P2 := Classical.byContradiction (fun u => c132 u v5 v6 v7 v13)
                      have v19 : ¬P19 := (fun u => c12 v2 v9 v15 u)
                      have v18 : ¬P18 := (fun u => c15 v2 v12 u v19)
                      have v11 : ¬P11 := (fun u => c81 u v12 v16 v18)
                      have v4 : P4 := Classical.byContradiction (fun u => c160 v3 u v6 v7 v11)
                      have v20 : ¬P20 := (fun u => c34 v4 v9 v16 u)
                      exact c37 v4 v10 v18 v20
                  ·
                    have v14 : P14 := Classical.byContradiction (fun u => c108 v1 v5 v6 v7 u)
                    have v9 : P9 := Classical.byContradiction (fun u => c174 v1 v5 v6 v7 u)
                    by_cases v2 : P2
                    ·
                      have v19 : ¬P19 := (fun u => c12 v2 v9 v15 u)
                      have v18 : ¬P18 := (fun u => c15 v2 v12 u v19)
                      have v11 : ¬P11 := (fun u => c81 u v12 v16 v18)
                      have v4 : P4 := Classical.byContradiction (fun u => c160 v3 u v6 v7 v11)
                      have v20 : ¬P20 := (fun u => c34 v4 v9 v16 u)
                      exact c37 v4 v10 v18 v20
                    ·
                      have v13 : P13 := Classical.byContradiction (fun u => c132 v2 v5 v6 v7 u)
                      have v18 : ¬P18 := (fun u => c78 v10 v13 v15 u)
                      have v11 : ¬P11 := (fun u => c81 u v12 v16 v18)
                      have v4 : P4 := Classical.byContradiction (fun u => c160 v3 u v6 v7 v11)
                      have v20 : ¬P20 := (fun u => c34 v4 v9 v16 u)
                      exact c37 v4 v10 v18 v20
            ·
              by_cases v3 : P3
              ·
                have v17 : ¬P17 := (fun u => c24 v3 v12 v16 u)
                have v1 : ¬P1 := (fun u => c3 u v10 v15 v17)
                have v18 : ¬P18 := (fun u => c26 v3 v12 v16 u)
                have v19 : ¬P19 := (fun u => c28 v3 v12 v16 u)
                by_cases v9 : P9
                ·
                  have v14 : ¬P14 := (fun u => c77 v9 u v15 v16)
                  have v7 : P7 := Classical.byContradiction (fun u => c108 v1 v5 v6 u v14)
                  have v20 : ¬P20 := (fun u => c70 v7 v9 v19 u)
                  have v4 : ¬P4 := (fun u => c35 u v9 v16 v20)
                  exact c110 v1 v4 v5 v6 v14
                ·
                  have v7 : P7 := Classical.byContradiction (fun u => c174 v1 v5 v6 u v9)
                  have v20 : ¬P20 := (fun u => c72 v7 v10 v17 u)
                  have v4 : ¬P4 := (fun u => c37 u v10 v18 v20)
                  exact c176 v1 v4 v5 v6 v9
              ·
                by_cases v1 : P1
                ·
                  have v17 : P17 := Classical.byContradiction (fun u => c3 v1 v10 v15 u)
                  exact c4 v1 v12 v16 v17
                ·
                  by_cases v7 : P7
                  ·
                    by_cases v2 : P2
                    ·
                      by_cases v19 : P19
                      ·
                        have v9 : ¬P9 := (fun u => c12 v2 u v15 v19)
                        have v18 : P18 := Classical.byContradiction (fun u => c14 v2 v12 u v19)
                        have v13 : ¬P13 := (fun u => c16 v2 u v15 v18)
                        have v17 : P17 := Classical.byContradiction (fun u => c74 v7 v12 u v19)
                        have v20 : P20 := Classical.byContradiction (fun u => c73 v7 v10 v17 u)
                        have v4 : ¬P4 := (fun u => c36 u v10 v18 v20)
                        exact c130 v4 v5 v6 v9 v13
                      ·
                        have v18 : ¬P18 := (fun u => c15 v2 v12 u v19)
                        have v17 : ¬P17 := (fun u => c75 v7 v12 u v19)
                        have v20 : ¬P20 := (fun u => c72 v7 v10 v17 u)
                        have v4 : ¬P4 := (fun u => c37 u v10 v18 v20)
                        have v14 : P14 := Classical.byContradiction (fun u => c110 v1 v4 v5 v6 u)
                        have v9 : ¬P9 := (fun u => c77 u v14 v15 v16)
                        exact c176 v1 v4 v5 v6 v9
                    ·
                      have v14 : P14 := Classical.byContradiction (fun u => c111 v1 v2 v3 v6 u)
                      have v9 : ¬P9 := (fun u => c77 u v14 v15 v16)
                      exact c177 v1 v2 v3 v6 v9
                  ·
                    have v14 : P14 := Classical.byContradiction (fun u => c108 v1 v5 v6 v7 u)
                    have v9 : ¬P9 := (fun u => c77 u v14 v15 v16)
                    exact c174 v1 v5 v6 v7 v9
          ·
            by_cases v4 : P4
            ·
              by_cases v13 : P13
              ·
                have v18 : ¬P18 := (fun u => c78 v10 v13 v15 u)
                have v20 : P20 := Classical.byContradiction (fun u => c37 v4 v10 v18 u)
                by_cases v3 : P3
                ·
                  have v16 : ¬P16 := (fun u => c21 v3 v4 u v18)
                  have v19 : ¬P19 := (fun u => c30 v3 v13 v18 u)
                  by_cases v17 : P17
                  ·
                    have v8 : ¬P8 := (fun u => c23 v3 u v17 v19)
                    have v14 : ¬P14 := (fun u => c32 v3 u v16 v17)
                    have v9 : P9 := Classical.byContradiction (fun u => c92 v6 v8 u v12 v14)
                    have v7 : ¬P7 := (fun u => c70 u v9 v19 v20)
                    exact c94 v6 v7 v8 v12 v14
                  ·
                    have v1 : ¬P1 := (fun u => c3 u v10 v15 v17)
                    have v7 : ¬P7 := (fun u => c72 u v10 v17 v20)
                    have v14 : P14 := Classical.byContradiction (fun u => c108 v1 v5 v6 v7 u)
                    have v9 : ¬P9 := (fun u => c77 u v14 v15 v16)
                    exact c174 v1 v5 v6 v7 v9
                ·
                  by_cases v9 : P9
                  ·
                    have v16 : ¬P16 := (fun u => c34 v4 v9 u v20)
                    have v14 : ¬P14 := (fun u => c77 v9 u v15 v16)
                    have v7 : P7 := Classical.byContradiction (fun u => c95 v3 v6 u v12 v14)
                    have v19 : P19 := Classical.byContradiction (fun u => c70 v7 v9 u v20)
                    have v2 : ¬P2 := (fun u => c12 u v9 v15 v19)
                    exact c96 v2 v3 v6 v12 v14
                  ·
                    by_cases v1 : P1
                    ·
                      have v17 : P17 := Classical.byContradiction (fun u => c3 v1 v10 v15 u)
                      by_cases v11 : P11
                      ·
                        have v16 : ¬P16 := (fun u => c38 v4 v11 u v18)
                        have v14 : ¬P14 := (fun u => c7 v1 u v15 v16)
                        have v8 : P8 := Classical.byContradiction (fun u => c92 v6 u v9 v12 v14)
                        have v7 : P7 := Classical.byContradiction (fun u => c95 v3 v6 u v12 v14)
                        have v19 : P19 := Classical.byContradiction (fun u => c67 v7 v8 v17 u)
                        have v2 : ¬P2 := (fun u => c18 u v13 v15 v19)
                        exact c96 v2 v3 v6 v12 v14
                      ·
                        have v8 : P8 := Classical.byContradiction (fun u => c139 v3 u v9 v11 v12)
                        have v7 : P7 := Classical.byContradiction (fun u => c157 v3 v6 u v9 v11)
                        have v19 : P19 := Classical.byContradiction (fun u => c67 v7 v8 v17 u)
                        have v2 : ¬P2 := (fun u => c18 u v13 v15 v19)
                        exact c158 v2 v3 v6 v9 v11
                    ·
                      have v8 : P8 := Classical.byContradiction (fun u => c143 v1 v3 u v9 v12)
                      have v7 : P7 := Classical.byContradiction (fun u => c174 v1 v5 v6 u v9)
                      have v17 : P17 := Classical.byContradiction (fun u => c68 v7 v8 u v20)
                      have v19 : P19 := Classical.byContradiction (fun u => c67 v7 v8 v17 u)
                      have v2 : ¬P2 := (fun u => c18 u v13 v15 v19)
                      exact c177 v1 v2 v3 v6 v9
              ·
                by_cases v7 : P7
                ·
                  by_cases v20 : P20
                  ·
                    have v18 : ¬P18 := (fun u => c36 v4 v10 u v20)
                    have v17 : P17 := Classical.byContradiction (fun u => c72 v7 v10 u v20)
                    by_cases v9 : P9
                    ·
                      have v16 : ¬P16 := (fun u => c34 v4 v9 u v20)
                      have v19 : P19 := Classical.byContradiction (fun u => c70 v7 v9 u v20)
                      have v2 : ¬P2 := (fun u => c12 u v9 v15 v19)
                      have v14 : ¬P14 := (fun u => c77 v9 u v15 v16)
                      exact c86 v2 v6 v12 v13 v14
                    ·
                      have v14 : P14 := Classical.byContradiction (fun u => c84 v6 v9 v12 v13 u)
                      by_cases v3 : P3
                      ·
                        have v16 : ¬P16 := (fun u => c21 v3 v4 u v18)
                        exact c32 v3 v14 v16 v17
                      ·
                        have v11 : P11 := Classical.byContradiction (fun u => c113 v3 v9 u v12 v13)
                        have v16 : ¬P16 := (fun u => c38 v4 v11 u v18)
                        have v1 : ¬P1 := (fun u => c7 u v14 v15 v16)
                        exact c117 v1 v3 v9 v12 v13
                  ·
                    have v18 : P18 := Classical.byContradiction (fun u => c37 v4 v10 u v20)
                    have v17 : ¬P17 := (fun u => c73 v7 v10 u v20)
                    have v1 : ¬P1 := (fun u => c3 u v10 v15 v17)
                    have v14 : P14 := Classical.byContradiction (fun u => c87 v1 v5 v12 v13 u)
                    have v3 : P3 := Classical.byContradiction (fun u => c121 v1 u v5 v12 v13)
                    have v16 : P16 := Classical.byContradiction (fun u => c20 v3 v4 u v18)
                    exact c33 v3 v14 v16 v17
                ·
                  have v8 : P8 := Classical.byContradiction (fun u => c118 v5 v7 u v12 v13)
                  have v3 : P3 := Classical.byContradiction (fun u => c119 u v5 v7 v12 v13)
                  have v9 : P9 := Classical.byContradiction (fun u => c129 v5 v6 v7 u v13)
                  have v2 : P2 := Classical.byContradiction (fun u => c132 u v5 v6 v7 v13)
                  have v19 : ¬P19 := (fun u => c12 v2 v9 v15 u)
                  have v17 : ¬P17 := (fun u => c23 v3 v8 u v19)
                  have v1 : ¬P1 := (fun u => c3 u v10 v15 v17)
                  have v14 : P14 := Classical.byContradiction (fun u => c87 v1 v5 v12 v13 u)
                  have v16 : ¬P16 := (fun u => c33 v3 v14 u v17)
                  exact c77 v9 v14 v15 v16
            ·
              by_cases v13 : P13
              ·
                have v18 : ¬P18 := (fun u => c78 v10 v13 v15 u)
                by_cases v3 : P3
                ·
                  have v19 : ¬P19 := (fun u => c30 v3 v13 v18 u)
                  by_cases v1 : P1
                  ·
                    have v17 : P17 := Classical.byContradiction (fun u => c3 v1 v10 v15 u)
                    have v8 : ¬P8 := (fun u => c23 v3 u v17 v19)
                    have v9 : P9 := Classical.byContradiction (fun u => c142 v4 v6 v8 u v12)
                    have v7 : P7 := Classical.byContradiction (fun u => c144 v4 v6 u v8 v12)
                    have v20 : ¬P20 := (fun u => c70 v7 v9 v19 u)
                    exact c73 v7 v10 v17 v20
                  ·
                    have v14 : P14 := Classical.byContradiction (fun u => c97 v1 v4 v5 v12 u)
                    have v9 : P9 := Classical.byContradiction (fun u => c176 v1 v4 v5 v6 u)
                    have v16 : P16 := Classical.byContradiction (fun u => c77 v9 v14 v15 u)
                    have v17 : P17 := Classical.byContradiction (fun u => c33 v3 v14 v16 u)
                    have v8 : ¬P8 := (fun u => c23 v3 u v17 v19)
                    have v7 : P7 := Classical.byContradiction (fun u => c144 v4 v6 u v8 v12)
                    have v20 : ¬P20 := (fun u => c70 v7 v9 v19 u)
                    exact c73 v7 v10 v17 v20
                ·
                  have v7 : P7 := Classical.byContradiction (fun u => c146 v3 v4 v6 u v12)
                  have v2 : P2 := Classical.byContradiction (fun u => c148 u v3 v4 v6 v12)
                  have v19 : ¬P19 := (fun u => c18 v2 v13 v15 u)
                  have v1 : P1 := Classical.byContradiction (fun u => c149 u v3 v4 v5 v12)
                  have v17 : P17 := Classical.byContradiction (fun u => c3 v1 v10 v15 u)
                  have v8 : ¬P8 := (fun u => c67 v7 u v17 v19)
                  have v20 : P20 := Classical.byContradiction (fun u => c73 v7 v10 v17 u)
                  have v9 : ¬P9 := (fun u => c70 v7 u v19 v20)
                  exact c142 v4 v6 v8 v9 v12
              ·
                have v9 : P9 := Classical.byContradiction (fun u => c116 v4 v6 u v12 v13)
                have v2 : P2 := Classical.byContradiction (fun u => c120 u v4 v6 v12 v13)
                have v19 : ¬P19 := (fun u => c12 v2 v9 v15 u)
                by_cases v7 : P7
                ·
                  have v20 : ¬P20 := (fun u => c70 v7 v9 v19 u)
                  have v17 : ¬P17 := (fun u => c73 v7 v10 u v20)
                  have v1 : ¬P1 := (fun u => c3 u v10 v15 v17)
                  have v14 : P14 := Classical.byContradiction (fun u => c87 v1 v5 v12 v13 u)
                  have v16 : P16 := Classical.byContradiction (fun u => c77 v9 v14 v15 u)
                  have v3 : ¬P3 := (fun u => c33 u v14 v16 v17)
                  exact c121 v1 v3 v5 v12 v13
                ·
                  have v8 : P8 := Classical.byContradiction (fun u => c118 v5 v7 u v12 v13)
                  have v3 : P3 := Classical.byContradiction (fun u => c119 u v5 v7 v12 v13)
                  have v17 : ¬P17 := (fun u => c23 v3 v8 u v19)
                  have v1 : ¬P1 := (fun u => c3 u v10 v15 v17)
                  have v14 : P14 := Classical.byContradiction (fun u => c87 v1 v5 v12 v13 u)
                  have v16 : ¬P16 := (fun u => c33 v3 v14 u v17)
                  exact c77 v9 v14 v15 v16
      ·
        by_cases v12 : P12
        ·
          by_cases v3 : P3
          ·
            by_cases v16 : P16
            ·
              have v17 : P17 := Classical.byContradiction (fun u => c25 v3 v12 v16 u)
              have v18 : P18 := Classical.byContradiction (fun u => c27 v3 v12 v16 u)
              have v19 : P19 := Classical.byContradiction (fun u => c29 v3 v12 v16 u)
              by_cases v2 : P2
              ·
                have v5 : ¬P5 := (fun u => c10 v2 u v15 v18)
                have v9 : ¬P9 := (fun u => c12 v2 u v15 v19)
                have v13 : ¬P13 := (fun u => c16 v2 u v15 v18)
                have v11 : P11 := Classical.byContradiction (fun u => c122 v5 v9 v10 u v13)
                have v8 : P8 := Classical.byContradiction (fun u => c126 v5 u v9 v10 v13)
                have v7 : P7 := Classical.byContradiction (fun u => c129 v5 v6 u v9 v13)
                have v20 : P20 := Classical.byContradiction (fun u => c69 v7 v8 v17 u)
                have v4 : ¬P4 := (fun u => c40 u v11 v16 v20)
                exact c130 v4 v5 v6 v9 v13
              ·
                by_cases v9 : P9
                ·
                  by_cases v5 : P5
                  ·
                    by_cases v20 : P20
                    ·
                      have v4 : ¬P4 := (fun u => c34 u v9 v16 v20)
                      have v11 : ¬P11 := (fun u => c50 v5 u v18 v20)
                      exact c154 v2 v4 v6 v10 v11
                    ·
                      have v8 : ¬P8 := (fun u => c43 v5 u v17 v20)
                      have v7 : ¬P7 := (fun u => c71 u v9 v19 v20)
                      exact c166 v2 v6 v7 v8 v10
                  ·
                    have v7 : P7 := Classical.byContradiction (fun u => c168 v2 v5 v6 u v10)
                    have v20 : P20 := Classical.byContradiction (fun u => c71 v7 v9 v19 u)
                    have v4 : ¬P4 := (fun u => c34 u v9 v16 v20)
                    exact c170 v2 v4 v5 v6 v10
                ·
                  have v11 : P11 := Classical.byContradiction (fun u => c150 v2 v6 v9 v10 u)
                  have v8 : P8 := Classical.byContradiction (fun u => c164 v2 v6 u v9 v10)
                  by_cases v5 : P5
                  ·
                    have v20 : P20 := Classical.byContradiction (fun u => c43 v5 v8 v17 u)
                    exact c50 v5 v11 v18 v20
                  ·
                    have v7 : P7 := Classical.byContradiction (fun u => c168 v2 v5 v6 u v10)
                    have v20 : P20 := Classical.byContradiction (fun u => c69 v7 v8 v17 u)
                    have v4 : ¬P4 := (fun u => c40 u v11 v16 v20)
                    exact c170 v2 v4 v5 v6 v10
            ·
              have v17 : ¬P17 := (fun u => c24 v3 v12 v16 u)
              have v18 : ¬P18 := (fun u => c26 v3 v12 v16 u)
              have v19 : ¬P19 := (fun u => c28 v3 v12 v16 u)
              by_cases v14 : P14
              ·
                have v1 : ¬P1 := (fun u => c7 u v14 v15 v16)
                have v5 : ¬P5 := (fun u => c53 u v14 v15 v17)
                have v9 : ¬P9 := (fun u => c77 u v14 v15 v16)
                have v11 : P11 := Classical.byContradiction (fun u => c151 v1 v5 v9 v10 u)
                have v8 : P8 := Classical.byContradiction (fun u => c165 v1 v5 u v9 v10)
                have v7 : P7 := Classical.byContradiction (fun u => c174 v1 v5 v6 u v9)
                have v20 : ¬P20 := (fun u => c68 v7 v8 v17 u)
                have v4 : ¬P4 := (fun u => c41 u v11 v16 v20)
                exact c176 v1 v4 v5 v6 v9
              ·
                by_cases v9 : P9
                ·
                  by_cases v5 : P5
                  ·
                    by_cases v20 : P20
                    ·
                      have v8 : ¬P8 := (fun u => c42 v5 u v17 v20)
                      have v7 : ¬P7 := (fun u => c70 u v9 v19 v20)
                      exact c104 v6 v7 v8 v10 v14
                    ·
                      have v4 : ¬P4 := (fun u => c35 u v9 v16 v20)
                      have v11 : ¬P11 := (fun u => c51 v5 u v18 v20)
                      exact c100 v4 v6 v10 v11 v14
                  ·
                    have v7 : P7 := Classical.byContradiction (fun u => c105 v5 v6 u v10 v14)
                    have v20 : ¬P20 := (fun u => c70 v7 v9 v19 u)
                    have v4 : ¬P4 := (fun u => c35 u v9 v16 v20)
                    exact c106 v4 v5 v6 v10 v14
                ·
                  have v11 : P11 := Classical.byContradiction (fun u => c98 v6 v9 v10 u v14)
                  have v8 : P8 := Classical.byContradiction (fun u => c102 v6 u v9 v10 v14)
                  by_cases v5 : P5
                  ·
                    have v20 : ¬P20 := (fun u => c42 v5 v8 v17 u)
                    exact c51 v5 v11 v18 v20
                  ·
                    have v7 : P7 := Classical.byContradiction (fun u => c105 v5 v6 u v10 v14)
                    have v20 : ¬P20 := (fun u => c68 v7 v8 v17 u)
                    have v4 : ¬P4 := (fun u => c41 u v11 v16 v20)
                    exact c106 v4 v5 v6 v10 v14
          ·
            by_cases v2 : P2
            ·
              by_cases v11 : P11
              ·
                by_cases v18 : P18
                ·
                  have v5 : ¬P5 := (fun u => c10 v2 u v15 v18)
                  have v19 : P19 := Classical.byContradiction (fun u => c15 v2 v12 v18 u)
                  have v9 : ¬P9 := (fun u => c12 v2 u v15 v19)
                  have v13 : ¬P13 := (fun u => c16 v2 u v15 v18)
                  have v16 : P16 := Classical.byContradiction (fun u => c80 v11 v12 u v18)
                  have v8 : P8 := Classical.byContradiction (fun u => c126 v5 u v9 v10 v13)
                  have v7 : P7 := Classical.byContradiction (fun u => c129 v5 v6 u v9 v13)
                  have v17 : P17 := Classical.byContradiction (fun u => c66 v7 v8 u v19)
                  have v20 : P20 := Classical.byContradiction (fun u => c69 v7 v8 v17 u)
                  have v4 : ¬P4 := (fun u => c40 u v11 v16 v20)
                  exact c130 v4 v5 v6 v9 v13
                ·
                  have v19 : ¬P19 := (fun u => c14 v2 v12 v18 u)
                  have v16 : ¬P16 := (fun u => c81 v11 v12 u v18)
                  by_cases v14 : P14
                  ·
                    have v1 : ¬P1 := (fun u => c7 u v14 v15 v16)
                    have v9 : ¬P9 := (fun u => c77 u v14 v15 v16)
                    have v7 : P7 := Classical.byContradiction (fun u => c175 v1 v3 v6 u v9)
                    have v17 : ¬P17 := (fun u => c75 v7 v12 u v19)
                    have v5 : ¬P5 := (fun u => c53 u v14 v15 v17)
                    have v8 : P8 := Classical.byContradiction (fun u => c165 v1 v5 u v9 v10)
                    have v20 : ¬P20 := (fun u => c68 v7 v8 v17 u)
                    have v4 : ¬P4 := (fun u => c41 u v11 v16 v20)
                    exact c176 v1 v4 v5 v6 v9
                  ·
                    by_cases v7 : P7
                    ·
                      have v17 : ¬P17 := (fun u => c75 v7 v12 u v19)
                      by_cases v20 : P20
                      ·
                        have v8 : ¬P8 := (fun u => c68 v7 u v17 v20)
                        have v9 : ¬P9 := (fun u => c70 v7 u v19 v20)
                        exact c102 v6 v8 v9 v10 v14
                      ·
                        have v4 : ¬P4 := (fun u => c41 u v11 v16 v20)
                        have v5 : ¬P5 := (fun u => c51 u v11 v18 v20)
                        exact c106 v4 v5 v6 v10 v14
                    ·
                      have v8 : P8 := Classical.byContradiction (fun u => c104 v6 v7 u v10 v14)
                      have v5 : P5 := Classical.byContradiction (fun u => c105 u v6 v7 v10 v14)
                      have v20 : P20 := Classical.byContradiction (fun u => c51 v5 v11 v18 u)
                      have v17 : P17 := Classical.byContradiction (fun u => c42 v5 v8 u v20)
                      have v1 : ¬P1 := (fun u => c4 u v12 v16 v17)
                      exact c109 v1 v3 v6 v7 v14
              ·
                by_cases v7 : P7
                ·
                  by_cases v19 : P19
                  ·
                    have v9 : ¬P9 := (fun u => c12 v2 u v15 v19)
                    have v18 : P18 := Classical.byContradiction (fun u => c14 v2 v12 u v19)
                    have v5 : ¬P5 := (fun u => c10 v2 u v15 v18)
                    have v13 : ¬P13 := (fun u => c16 v2 u v15 v18)
                    exact c122 v5 v9 v10 v11 v13
                  ·
                    have v18 : ¬P18 := (fun u => c15 v2 v12 u v19)
                    have v17 : ¬P17 := (fun u => c75 v7 v12 u v19)
                    by_cases v14 : P14
                    ·
                      have v1 : ¬P1 := (fun u => c9 u v14 v15 v17)
                      have v5 : ¬P5 := (fun u => c53 u v14 v15 v17)
                      exact c155 v1 v3 v5 v10 v11
                    ·
                      have v9 : P9 := Classical.byContradiction (fun u => c98 v6 u v10 v11 v14)
                      have v20 : ¬P20 := (fun u => c70 v7 v9 v19 u)
                      have v4 : P4 := Classical.byContradiction (fun u => c100 u v6 v10 v11 v14)
                      have v16 : P16 := Classical.byContradiction (fun u => c35 v4 v9 u v20)
                      have v1 : ¬P1 := (fun u => c5 u v12 v16 v17)
                      exact c101 v1 v3 v10 v11 v14
                ·
                  have v8 : P8 := Classical.byContradiction (fun u => c152 v3 v7 u v10 v11)
                  have v5 : P5 := Classical.byContradiction (fun u => c153 v3 u v7 v10 v11)
                  have v18 : ¬P18 := (fun u => c10 v2 v5 v15 u)
                  have v19 : ¬P19 := (fun u => c14 v2 v12 v18 u)
                  have v9 : P9 := Classical.byContradiction (fun u => c157 v3 v6 v7 u v11)
                  have v4 : P4 := Classical.byContradiction (fun u => c160 v3 u v6 v7 v11)
                  by_cases v14 : P14
                  ·
                    have v17 : P17 := Classical.byContradiction (fun u => c53 v5 v14 v15 u)
                    have v20 : P20 := Classical.byContradiction (fun u => c43 v5 v8 v17 u)
                    have v16 : ¬P16 := (fun u => c34 v4 v9 u v20)
                    exact c77 v9 v14 v15 v16
                  ·
                    have v1 : P1 := Classical.byContradiction (fun u => c101 u v3 v10 v11 v14)
                    by_cases v16 : P16
                    ·
                      have v17 : P17 := Classical.byContradiction (fun u => c5 v1 v12 v16 u)
                      have v20 : ¬P20 := (fun u => c34 v4 v9 v16 u)
                      exact c43 v5 v8 v17 v20
                    ·
                      have v17 : ¬P17 := (fun u => c4 v1 v12 v16 u)
                      have v20 : P20 := Classical.byContradiction (fun u => c35 v4 v9 v16 u)
                      exact c42 v5 v8 v17 v20
            ·
              by_cases v11 : P11
              ·
                by_cases v5 : P5
                ·
                  by_cases v1 : P1
                  ·
                    by_cases v16 : P16
                    ·
                      have v17 : P17 := Classical.byContradiction (fun u => c5 v1 v12 v16 u)
                      have v18 : P18 := Classical.byContradiction (fun u => c81 v11 v12 v16 u)
                      have v20 : ¬P20 := (fun u => c50 v5 v11 v18 u)
                      have v8 : ¬P8 := (fun u => c43 v5 u v17 v20)
                      have v9 : P9 := Classical.byContradiction (fun u => c164 v2 v6 v8 u v10)
                      have v7 : P7 := Classical.byContradiction (fun u => c166 v2 v6 u v8 v10)
                      have v19 : ¬P19 := (fun u => c71 v7 v9 u v20)
                      exact c75 v7 v12 v17 v19
                    ·
                      have v17 : ¬P17 := (fun u => c4 v1 v12 v16 u)
                      have v14 : ¬P14 := (fun u => c7 v1 u v15 v16)
                      have v18 : ¬P18 := (fun u => c80 v11 v12 v16 u)
                      have v20 : P20 := Classical.byContradiction (fun u => c51 v5 v11 v18 u)
                      have v8 : ¬P8 := (fun u => c42 v5 u v17 v20)
                      have v9 : P9 := Classical.byContradiction (fun u => c102 v6 v8 u v10 v14)
                      have v7 : P7 := Classical.byContradiction (fun u => c104 v6 u v8 v10 v14)
                      have v19 : P19 := Classical.byContradiction (fun u => c70 v7 v9 u v20)
                      exact c74 v7 v12 v17 v19
                  ·
                    have v14 : P14 := Classical.byContradiction (fun u => c107 v1 v2 v3 v10 u)
                    have v17 : P17 := Classical.byContradiction (fun u => c53 v5 v14 v15 u)
                    have v9 : P9 := Classical.byContradiction (fun u => c177 v1 v2 v3 v6 u)
                    have v16 : P16 := Classical.byContradiction (fun u => c77 v9 v14 v15 u)
                    have v18 : P18 := Classical.byContradiction (fun u => c81 v11 v12 v16 u)
                    have v20 : ¬P20 := (fun u => c50 v5 v11 v18 u)
                    have v8 : ¬P8 := (fun u => c43 v5 u v17 v20)
                    have v7 : P7 := Classical.byContradiction (fun u => c166 v2 v6 u v8 v10)
                    have v19 : ¬P19 := (fun u => c71 v7 v9 u v20)
                    exact c75 v7 v12 v17 v19
                ·
                  have v7 : P7 := Classical.byContradiction (fun u => c168 v2 v5 v6 u v10)
                  have v4 : P4 := Classical.byContradiction (fun u => c170 v2 u v5 v6 v10)
                  have v1 : P1 := Classical.byContradiction (fun u => c171 u v2 v3 v5 v10)
                  by_cases v16 : P16
                  ·
                    have v17 : P17 := Classical.byContradiction (fun u => c5 v1 v12 v16 u)
                    have v18 : P18 := Classical.byContradiction (fun u => c38 v4 v11 v16 u)
                    have v20 : ¬P20 := (fun u => c40 v4 v11 v16 u)
                    have v8 : ¬P8 := (fun u => c69 v7 u v17 v20)
                    have v19 : P19 := Classical.byContradiction (fun u => c75 v7 v12 v17 u)
                    have v9 : ¬P9 := (fun u => c71 v7 u v19 v20)
                    exact c164 v2 v6 v8 v9 v10
                  ·
                    have v17 : ¬P17 := (fun u => c4 v1 v12 v16 u)
                    have v14 : ¬P14 := (fun u => c7 v1 u v15 v16)
                    have v18 : ¬P18 := (fun u => c39 v4 v11 v16 u)
                    have v20 : P20 := Classical.byContradiction (fun u => c41 v4 v11 v16 u)
                    have v8 : ¬P8 := (fun u => c68 v7 u v17 v20)
                    have v19 : ¬P19 := (fun u => c74 v7 v12 v17 u)
                    have v9 : ¬P9 := (fun u => c70 v7 u v19 v20)
                    exact c102 v6 v8 v9 v10 v14
              ·
                have v9 : P9 := Classical.byContradiction (fun u => c150 v2 v6 u v10 v11)
                have v4 : P4 := Classical.byContradiction (fun u => c154 v2 u v6 v10 v11)
                by_cases v7 : P7
                ·
                  by_cases v1 : P1
                  ·
                    by_cases v17 : P17
                    ·
                      have v16 : P16 := Classical.byContradiction (fun u => c4 v1 v12 u v17)
                      have v20 : ¬P20 := (fun u => c34 v4 v9 v16 u)
                      have v8 : ¬P8 := (fun u => c69 v7 u v17 v20)
                      have v19 : ¬P19 := (fun u => c71 v7 v9 u v20)
                      exact c75 v7 v12 v17 v19
                    ·
                      have v16 : ¬P16 := (fun u => c5 v1 v12 u v17)
                      have v14 : ¬P14 := (fun u => c7 v1 u v15 v16)
                      have v20 : P20 := Classical.byContradiction (fun u => c35 v4 v9 v16 u)
                      have v8 : ¬P8 := (fun u => c68 v7 u v17 v20)
                      have v19 : P19 := Classical.byContradiction (fun u => c70 v7 v9 u v20)
                      exact c74 v7 v12 v17 v19
                  ·
                    have v14 : P14 := Classical.byContradiction (fun u => c101 v1 v3 v10 v11 u)
                    have v16 : P16 := Classical.byContradiction (fun u => c77 v9 v14 v15 u)
                    have v20 : ¬P20 := (fun u => c34 v4 v9 v16 u)
                    have v19 : ¬P19 := (fun u => c71 v7 v9 u v20)
                    have v17 : ¬P17 := (fun u => c75 v7 v12 u v19)
                    have v5 : ¬P5 := (fun u => c53 u v14 v15 v17)
                    exact c155 v1 v3 v5 v10 v11
                ·
                  have v8 : P8 := Classical.byContradiction (fun u => c152 v3 v7 u v10 v11)
                  have v5 : P5 := Classical.byContradiction (fun u => c153 v3 u v7 v10 v11)
                  by_cases v14 : P14
                  ·
                    have v17 : P17 := Classical.byContradiction (fun u => c53 v5 v14 v15 u)
                    have v20 : P20 := Classical.byContradiction (fun u => c43 v5 v8 v17 u)
                    have v16 : ¬P16 := (fun u => c34 v4 v9 u v20)
                    exact c77 v9 v14 v15 v16
                  ·
                    have v1 : P1 := Classical.byContradiction (fun u => c101 u v3 v10 v11 v14)
                    by_cases v16 : P16
                    ·
                      have v17 : P17 := Classical.byContradiction (fun u => c5 v1 v12 v16 u)
                      have v20 : ¬P20 := (fun u => c34 v4 v9 v16 u)
                      exact c43 v5 v8 v17 v20
                    ·
                      have v17 : ¬P17 := (fun u => c4 v1 v12 v16 u)
                      have v20 : P20 := Classical.byContradiction (fun u => c35 v4 v9 v16 u)
                      exact c42 v5 v8 v17 v20
        ·
          by_cases v14 : P14
          ·
            by_cases v5 : P5
            ·
              have v17 : P17 := Classical.byContradiction (fun u => c53 v5 v14 v15 u)
              by_cases v2 : P2
              ·
                have v18 : ¬P18 := (fun u => c10 v2 v5 v15 u)
                by_cases v9 : P9
                ·
                  have v19 : ¬P19 := (fun u => c12 v2 v9 v15 u)
                  have v16 : P16 := Classical.byContradiction (fun u => c77 v9 v14 v15 u)
                  by_cases v4 : P4
                  ·
                    have v3 : ¬P3 := (fun u => c21 u v4 v16 v18)
                    have v20 : ¬P20 := (fun u => c34 v4 v9 v16 u)
                    have v11 : ¬P11 := (fun u => c38 v4 u v16 v18)
                    have v8 : ¬P8 := (fun u => c43 v5 u v17 v20)
                    exact c137 v3 v8 v10 v11 v12
                  ·
                    by_cases v8 : P8
                    ·
                      have v3 : ¬P3 := (fun u => c23 u v8 v17 v19)
                      have v20 : P20 := Classical.byContradiction (fun u => c43 v5 v8 v17 u)
                      have v7 : ¬P7 := (fun u => c67 u v8 v17 v19)
                      exact c146 v3 v4 v6 v7 v12
                    ·
                      have v11 : P11 := Classical.byContradiction (fun u => c136 v4 v8 v10 u v12)
                      have v20 : P20 := Classical.byContradiction (fun u => c51 v5 v11 v18 u)
                      have v7 : ¬P7 := (fun u => c70 u v9 v19 v20)
                      exact c144 v4 v6 v7 v8 v12
                ·
                  by_cases v3 : P3
                  ·
                    have v16 : P16 := Classical.byContradiction (fun u => c32 v3 v14 u v17)
                    have v4 : ¬P4 := (fun u => c21 v3 u v16 v18)
                    have v13 : P13 := Classical.byContradiction (fun u => c116 v4 v6 v9 v12 u)
                    have v19 : ¬P19 := (fun u => c18 v2 v13 v15 u)
                    have v8 : ¬P8 := (fun u => c23 v3 u v17 v19)
                    exact c142 v4 v6 v8 v9 v12
                  ·
                    by_cases v11 : P11
                    ·
                      have v20 : P20 := Classical.byContradiction (fun u => c51 v5 v11 v18 u)
                      by_cases v4 : P4
                      ·
                        have v16 : ¬P16 := (fun u => c38 v4 v11 u v18)
                        have v1 : ¬P1 := (fun u => c7 u v14 v15 v16)
                        have v13 : P13 := Classical.byContradiction (fun u => c117 v1 v3 v9 v12 u)
                        have v19 : ¬P19 := (fun u => c18 v2 v13 v15 u)
                        have v8 : P8 := Classical.byContradiction (fun u => c143 v1 v3 u v9 v12)
                        have v7 : ¬P7 := (fun u => c67 u v8 v17 v19)
                        exact c175 v1 v3 v6 v7 v9
                      ·
                        have v13 : P13 := Classical.byContradiction (fun u => c116 v4 v6 v9 v12 u)
                        have v19 : ¬P19 := (fun u => c18 v2 v13 v15 u)
                        have v8 : P8 := Classical.byContradiction (fun u => c142 v4 v6 u v9 v12)
                        have v7 : ¬P7 := (fun u => c67 u v8 v17 v19)
                        exact c146 v3 v4 v6 v7 v12
                    ·
                      have v13 : P13 := Classical.byContradiction (fun u => c113 v3 v9 v11 v12 u)
                      have v19 : ¬P19 := (fun u => c18 v2 v13 v15 u)
                      have v8 : P8 := Classical.byContradiction (fun u => c137 v3 u v10 v11 v12)
                      have v20 : P20 := Classical.byContradiction (fun u => c43 v5 v8 v17 u)
                      have v7 : ¬P7 := (fun u => c67 u v8 v17 v19)
                      exact c157 v3 v6 v7 v9 v11
              ·
                by_cases v8 : P8
                ·
                  have v20 : P20 := Classical.byContradiction (fun u => c43 v5 v8 v17 u)
                  by_cases v3 : P3
                  ·
                    have v19 : P19 := Classical.byContradiction (fun u => c23 v3 v8 v17 u)
                    have v16 : P16 := Classical.byContradiction (fun u => c32 v3 v14 u v17)
                    by_cases v4 : P4
                    ·
                      have v18 : P18 := Classical.byContradiction (fun u => c21 v3 v4 v16 u)
                      have v9 : ¬P9 := (fun u => c34 v4 u v16 v20)
                      have v11 : ¬P11 := (fun u => c40 v4 u v16 v20)
                      exact c150 v2 v6 v9 v10 v11
                    ·
                      have v13 : P13 := Classical.byContradiction (fun u => c120 v2 v4 v6 v12 u)
                      have v18 : P18 := Classical.byContradiction (fun u => c30 v3 v13 u v19)
                      have v11 : ¬P11 := (fun u => c50 v5 u v18 v20)
                      exact c154 v2 v4 v6 v10 v11
                  ·
                    have v4 : P4 := Classical.byContradiction (fun u => c148 v2 v3 u v6 v12)
                    by_cases v9 : P9
                    ·
                      have v16 : ¬P16 := (fun u => c34 v4 v9 u v20)
                      exact c77 v9 v14 v15 v16
                    ·
                      have v11 : P11 := Classical.byContradiction (fun u => c150 v2 v6 v9 v10 u)
                      have v16 : ¬P16 := (fun u => c40 v4 v11 u v20)
                      have v1 : ¬P1 := (fun u => c7 u v14 v15 v16)
                      exact c177 v1 v2 v3 v6 v9
                ·
                  have v13 : P13 := Classical.byContradiction (fun u => c115 v2 v8 v10 v12 u)
                  have v3 : P3 := Classical.byContradiction (fun u => c141 v2 u v8 v10 v12)
                  have v16 : P16 := Classical.byContradiction (fun u => c32 v3 v14 u v17)
                  have v9 : P9 := Classical.byContradiction (fun u => c164 v2 v6 v8 u v10)
                  have v7 : P7 := Classical.byContradiction (fun u => c166 v2 v6 u v8 v10)
                  by_cases v4 : P4
                  ·
                    have v18 : P18 := Classical.byContradiction (fun u => c21 v3 v4 v16 u)
                    have v19 : P19 := Classical.byContradiction (fun u => c31 v3 v13 v18 u)
                    have v20 : ¬P20 := (fun u => c34 v4 v9 v16 u)
                    exact c71 v7 v9 v19 v20
                  ·
                    have v11 : P11 := Classical.byContradiction (fun u => c136 v4 v8 v10 u v12)
                    by_cases v18 : P18
                    ·
                      have v19 : P19 := Classical.byContradiction (fun u => c31 v3 v13 v18 u)
                      have v20 : ¬P20 := (fun u => c50 v5 v11 v18 u)
                      exact c71 v7 v9 v19 v20
                    ·
                      have v19 : ¬P19 := (fun u => c30 v3 v13 v18 u)
                      have v20 : P20 := Classical.byContradiction (fun u => c51 v5 v11 v18 u)
                      exact c70 v7 v9 v19 v20
            ·
              by_cases v9 : P9
              ·
                have v16 : P16 := Classical.byContradiction (fun u => c77 v9 v14 v15 u)
                by_cases v3 : P3
                ·
                  have v17 : P17 := Classical.byContradiction (fun u => c33 v3 v14 v16 u)
                  by_cases v4 : P4
                  ·
                    have v18 : P18 := Classical.byContradiction (fun u => c21 v3 v4 v16 u)
                    have v20 : ¬P20 := (fun u => c34 v4 v9 v16 u)
                    by_cases v2 : P2
                    ·
                      have v19 : ¬P19 := (fun u => c12 v2 v9 v15 u)
                      have v13 : ¬P13 := (fun u => c16 v2 u v15 v18)
                      have v8 : ¬P8 := (fun u => c23 v3 u v17 v19)
                      exact c114 v5 v8 v10 v12 v13
                    ·
                      have v7 : P7 := Classical.byContradiction (fun u => c168 v2 v5 v6 u v10)
                      have v8 : ¬P8 := (fun u => c69 v7 u v17 v20)
                      have v19 : ¬P19 := (fun u => c71 v7 v9 u v20)
                      have v13 : ¬P13 := (fun u => c31 v3 u v18 v19)
                      exact c114 v5 v8 v10 v12 v13
                  ·
                    have v8 : P8 := Classical.byContradiction (fun u => c140 v4 v5 u v10 v12)
                    have v19 : P19 := Classical.byContradiction (fun u => c23 v3 v8 v17 u)
                    have v2 : ¬P2 := (fun u => c12 u v9 v15 v19)
                    exact c170 v2 v4 v5 v6 v10
                ·
                  by_cases v2 : P2
                  ·
                    have v19 : ¬P19 := (fun u => c12 v2 v9 v15 u)
                    by_cases v4 : P4
                    ·
                      have v20 : ¬P20 := (fun u => c34 v4 v9 v16 u)
                      by_cases v13 : P13
                      ·
                        have v18 : ¬P18 := (fun u => c16 v2 v13 v15 u)
                        have v11 : ¬P11 := (fun u => c38 v4 u v16 v18)
                        have v8 : P8 := Classical.byContradiction (fun u => c137 v3 u v10 v11 v12)
                        have v7 : P7 := Classical.byContradiction (fun u => c153 v3 v5 u v10 v11)
                        have v17 : ¬P17 := (fun u => c67 v7 v8 u v19)
                        have v1 : ¬P1 := (fun u => c9 u v14 v15 v17)
                        exact c155 v1 v3 v5 v10 v11
                      ·
                        have v8 : P8 := Classical.byContradiction (fun u => c114 v5 u v10 v12 v13)
                        have v7 : P7 := Classical.byContradiction (fun u => c119 v3 v5 u v12 v13)
                        have v17 : ¬P17 := (fun u => c67 v7 v8 u v19)
                        have v1 : ¬P1 := (fun u => c9 u v14 v15 v17)
                        exact c121 v1 v3 v5 v12 v13
                    ·
                      have v8 : P8 := Classical.byContradiction (fun u => c140 v4 v5 u v10 v12)
                      have v7 : P7 := Classical.byContradiction (fun u => c146 v3 v4 v6 u v12)
                      have v17 : ¬P17 := (fun u => c67 v7 v8 u v19)
                      have v1 : ¬P1 := (fun u => c9 u v14 v15 v17)
                      exact c149 v1 v3 v4 v5 v12
                  ·
                    have v8 : P8 := Classical.byContradiction (fun u => c141 v2 v3 u v10 v12)
                    have v4 : P4 := Classical.byContradiction (fun u => c148 v2 v3 u v6 v12)
                    have v20 : ¬P20 := (fun u => c34 v4 v9 v16 u)
                    have v7 : P7 := Classical.byContradiction (fun u => c168 v2 v5 v6 u v10)
                    have v17 : ¬P17 := (fun u => c69 v7 v8 u v20)
                    have v1 : ¬P1 := (fun u => c9 u v14 v15 v17)
                    exact c171 v1 v2 v3 v5 v10
              ·
                by_cases v13 : P13
                ·
                  by_cases v3 : P3
                  ·
                    by_cases v4 : P4
                    ·
                      by_cases v16 : P16
                      ·
                        have v18 : P18 := Classical.byContradiction (fun u => c21 v3 v4 v16 u)
                        have v2 : ¬P2 := (fun u => c16 u v13 v15 v18)
                        have v19 : P19 := Classical.byContradiction (fun u => c31 v3 v13 v18 u)
                        have v17 : P17 := Classical.byContradiction (fun u => c33 v3 v14 v16 u)
                        have v11 : P11 := Classical.byContradiction (fun u => c150 v2 v6 v9 v10 u)
                        have v20 : ¬P20 := (fun u => c40 v4 v11 v16 u)
                        have v8 : P8 := Classical.byContradiction (fun u => c164 v2 v6 u v9 v10)
                        have v7 : ¬P7 := (fun u => c69 u v8 v17 v20)
                        exact c168 v2 v5 v6 v7 v10
                      ·
                        have v1 : ¬P1 := (fun u => c7 u v14 v15 v16)
                        have v18 : ¬P18 := (fun u => c20 v3 v4 v16 u)
                        have v19 : ¬P19 := (fun u => c30 v3 v13 v18 u)
                        have v17 : ¬P17 := (fun u => c32 v3 v14 v16 u)
                        have v11 : P11 := Classical.byContradiction (fun u => c151 v1 v5 v9 v10 u)
                        have v20 : P20 := Classical.byContradiction (fun u => c41 v4 v11 v16 u)
                        have v8 : P8 := Classical.byContradiction (fun u => c165 v1 v5 u v9 v10)
                        have v7 : ¬P7 := (fun u => c68 u v8 v17 v20)
                        exact c174 v1 v5 v6 v7 v9
                    ·
                      have v8 : P8 := Classical.byContradiction (fun u => c140 v4 v5 u v10 v12)
                      have v2 : P2 := Classical.byContradiction (fun u => c170 u v4 v5 v6 v10)
                      have v18 : ¬P18 := (fun u => c16 v2 v13 v15 u)
                      have v19 : ¬P19 := (fun u => c18 v2 v13 v15 u)
                      have v17 : ¬P17 := (fun u => c23 v3 v8 u v19)
                      have v1 : ¬P1 := (fun u => c9 u v14 v15 v17)
                      exact c176 v1 v4 v5 v6 v9
                  ·
                    by_cases v1 : P1
                    ·
                      have v16 : P16 := Classical.byContradiction (fun u => c7 v1 v14 v15 u)
                      have v17 : P17 := Classical.byContradiction (fun u => c9 v1 v14 v15 u)
                      by_cases v2 : P2
                      ·
                        have v18 : ¬P18 := (fun u => c16 v2 v13 v15 u)
                        have v19 : ¬P19 := (fun u => c18 v2 v13 v15 u)
                        by_cases v4 : P4
                        ·
                          have v11 : ¬P11 := (fun u => c38 v4 u v16 v18)
                          have v8 : P8 := Classical.byContradiction (fun u => c137 v3 u v10 v11 v12)
                          have v7 : ¬P7 := (fun u => c67 u v8 v17 v19)
                          exact c153 v3 v5 v7 v10 v11
                        ·
                          have v8 : P8 := Classical.byContradiction (fun u => c140 v4 v5 u v10 v12)
                          have v7 : ¬P7 := (fun u => c67 u v8 v17 v19)
                          exact c146 v3 v4 v6 v7 v12
                      ·
                        have v8 : P8 := Classical.byContradiction (fun u => c141 v2 v3 u v10 v12)
                        have v4 : P4 := Classical.byContradiction (fun u => c148 v2 v3 u v6 v12)
                        have v11 : P11 := Classical.byContradiction (fun u => c150 v2 v6 v9 v10 u)
                        have v18 : P18 := Classical.byContradiction (fun u => c38 v4 v11 v16 u)
                        have v20 : ¬P20 := (fun u => c40 v4 v11 v16 u)
                        have v7 : ¬P7 := (fun u => c69 u v8 v17 v20)
                        exact c168 v2 v5 v6 v7 v10
                    ·
                      have v8 : P8 := Classical.byContradiction (fun u => c143 v1 v3 u v9 v12)
                      have v4 : P4 := Classical.byContradiction (fun u => c149 v1 v3 u v5 v12)
                      have v11 : P11 := Classical.byContradiction (fun u => c151 v1 v5 v9 v10 u)
                      have v2 : P2 := Classical.byContradiction (fun u => c171 v1 u v3 v5 v10)
                      have v18 : ¬P18 := (fun u => c16 v2 v13 v15 u)
                      have v19 : ¬P19 := (fun u => c18 v2 v13 v15 u)
                      have v16 : ¬P16 := (fun u => c38 v4 v11 u v18)
                      have v20 : P20 := Classical.byContradiction (fun u => c41 v4 v11 v16 u)
                      have v7 : P7 := Classical.byContradiction (fun u => c174 v1 v5 v6 u v9)
                      have v17 : ¬P17 := (fun u => c67 v7 v8 u v19)
                      exact c68 v7 v8 v17 v20
                ·
                  have v8 : P8 := Classical.byContradiction (fun u => c114 v5 u v10 v12 v13)
                  have v4 : P4 := Classical.byContradiction (fun u => c116 u v6 v9 v12 v13)
                  have v11 : P11 := Classical.byContradiction (fun u => c122 v5 v9 v10 u v13)
                  have v7 : P7 := Classical.byContradiction (fun u => c129 v5 v6 u v9 v13)
                  by_cases v16 : P16
                  ·
                    have v18 : P18 := Classical.byContradiction (fun u => c38 v4 v11 v16 u)
                    have v20 : ¬P20 := (fun u => c40 v4 v11 v16 u)
                    have v17 : ¬P17 := (fun u => c69 v7 v8 u v20)
                    have v1 : ¬P1 := (fun u => c9 u v14 v15 v17)
                    have v3 : ¬P3 := (fun u => c33 u v14 v16 v17)
                    exact c117 v1 v3 v9 v12 v13
                  ·
                    have v1 : ¬P1 := (fun u => c7 u v14 v15 v16)
                    have v18 : ¬P18 := (fun u => c39 v4 v11 v16 u)
                    have v20 : P20 := Classical.byContradiction (fun u => c41 v4 v11 v16 u)
                    have v17 : P17 := Classical.byContradiction (fun u => c68 v7 v8 u v20)
                    have v3 : ¬P3 := (fun u => c32 u v14 v16 v17)
                    exact c117 v1 v3 v9 v12 v13
          ·
            by_cases v5 : P5
            ·
              by_cases v2 : P2
              ·
                have v18 : ¬P18 := (fun u => c10 v2 v5 v15 u)
                by_cases v9 : P9
                ·
                  have v19 : ¬P19 := (fun u => c12 v2 v9 v15 u)
                  by_cases v11 : P11
                  ·
                    have v20 : P20 := Classical.byContradiction (fun u => c51 v5 v11 v18 u)
                    have v7 : ¬P7 := (fun u => c70 u v9 v19 v20)
                    have v8 : P8 := Classical.byContradiction (fun u => c94 v6 v7 u v12 v14)
                    have v17 : P17 := Classical.byContradiction (fun u => c42 v5 v8 u v20)
                    have v3 : ¬P3 := (fun u => c23 u v8 v17 v19)
                    exact c95 v3 v6 v7 v12 v14
                  ·
                    have v4 : P4 := Classical.byContradiction (fun u => c88 u v10 v11 v12 v14)
                    have v3 : P3 := Classical.byContradiction (fun u => c89 u v10 v11 v12 v14)
                    have v16 : ¬P16 := (fun u => c21 v3 v4 u v18)
                    have v20 : P20 := Classical.byContradiction (fun u => c35 v4 v9 v16 u)
                    have v7 : ¬P7 := (fun u => c70 u v9 v19 v20)
                    have v8 : P8 := Classical.byContradiction (fun u => c94 v6 v7 u v12 v14)
                    have v17 : ¬P17 := (fun u => c23 v3 v8 u v19)
                    exact c42 v5 v8 v17 v20
                ·
                  have v13 : P13 := Classical.byContradiction (fun u => c84 v6 v9 v12 u v14)
                  have v19 : ¬P19 := (fun u => c18 v2 v13 v15 u)
                  have v8 : P8 := Classical.byContradiction (fun u => c92 v6 u v9 v12 v14)
                  have v11 : P11 := Classical.byContradiction (fun u => c98 v6 v9 v10 u v14)
                  have v20 : P20 := Classical.byContradiction (fun u => c51 v5 v11 v18 u)
                  have v17 : P17 := Classical.byContradiction (fun u => c42 v5 v8 u v20)
                  have v3 : ¬P3 := (fun u => c23 u v8 v17 v19)
                  have v7 : ¬P7 := (fun u => c67 u v8 v17 v19)
                  exact c95 v3 v6 v7 v12 v14
              ·
                have v13 : P13 := Classical.byContradiction (fun u => c83 v2 v10 v12 u v14)
                have v3 : P3 := Classical.byContradiction (fun u => c91 v2 u v10 v12 v14)
                by_cases v8 : P8
                ·
                  by_cases v11 : P11
                  ·
                    by_cases v20 : P20
                    ·
                      have v17 : P17 := Classical.byContradiction (fun u => c42 v5 v8 u v20)
                      have v19 : P19 := Classical.byContradiction (fun u => c23 v3 v8 v17 u)
                      have v18 : P18 := Classical.byContradiction (fun u => c30 v3 v13 u v19)
                      exact c50 v5 v11 v18 v20
                    ·
                      have v17 : ¬P17 := (fun u => c43 v5 v8 u v20)
                      have v19 : ¬P19 := (fun u => c22 v3 v8 v17 u)
                      have v18 : ¬P18 := (fun u => c31 v3 v13 u v19)
                      exact c51 v5 v11 v18 v20
                  ·
                    have v4 : P4 := Classical.byContradiction (fun u => c88 u v10 v11 v12 v14)
                    have v9 : P9 := Classical.byContradiction (fun u => c98 v6 u v10 v11 v14)
                    by_cases v17 : P17
                    ·
                      have v19 : P19 := Classical.byContradiction (fun u => c23 v3 v8 v17 u)
                      have v18 : P18 := Classical.byContradiction (fun u => c30 v3 v13 u v19)
                      have v16 : P16 := Classical.byContradiction (fun u => c20 v3 v4 u v18)
                      have v20 : ¬P20 := (fun u => c34 v4 v9 v16 u)
                      exact c43 v5 v8 v17 v20
                    ·
                      have v19 : ¬P19 := (fun u => c22 v3 v8 v17 u)
                      have v18 : ¬P18 := (fun u => c31 v3 v13 u v19)
                      have v16 : ¬P16 := (fun u => c21 v3 v4 u v18)
                      have v20 : P20 := Classical.byContradiction (fun u => c35 v4 v9 v16 u)
                      exact c42 v5 v8 v17 v20
                ·
                  have v9 : P9 := Classical.byContradiction (fun u => c92 v6 v8 u v12 v14)
                  have v7 : P7 := Classical.byContradiction (fun u => c94 v6 u v8 v12 v14)
                  by_cases v4 : P4
                  ·
                    by_cases v16 : P16
                    ·
                      have v18 : P18 := Classical.byContradiction (fun u => c21 v3 v4 v16 u)
                      have v19 : P19 := Classical.byContradiction (fun u => c31 v3 v13 v18 u)
                      have v20 : ¬P20 := (fun u => c34 v4 v9 v16 u)
                      exact c71 v7 v9 v19 v20
                    ·
                      have v18 : ¬P18 := (fun u => c20 v3 v4 v16 u)
                      have v19 : ¬P19 := (fun u => c30 v3 v13 v18 u)
                      have v20 : P20 := Classical.byContradiction (fun u => c35 v4 v9 v16 u)
                      exact c70 v7 v9 v19 v20
                  ·
                    have v11 : P11 := Classical.byContradiction (fun u => c88 v4 v10 u v12 v14)
                    by_cases v18 : P18
                    ·
                      have v19 : P19 := Classical.byContradiction (fun u => c31 v3 v13 v18 u)
                      have v20 : ¬P20 := (fun u => c50 v5 v11 v18 u)
                      exact c71 v7 v9 v19 v20
                    ·
                      have v19 : ¬P19 := (fun u => c30 v3 v13 v18 u)
                      have v20 : P20 := Classical.byContradiction (fun u => c51 v5 v11 v18 u)
                      exact c70 v7 v9 v19 v20
            ·
              have v13 : P13 := Classical.byContradiction (fun u => c82 v5 v10 v12 u v14)
              have v4 : P4 := Classical.byContradiction (fun u => c90 u v5 v10 v12 v14)
              have v7 : P7 := Classical.byContradiction (fun u => c105 v5 v6 u v10 v14)
              by_cases v9 : P9
              ·
                by_cases v3 : P3
                ·
                  by_cases v19 : P19
                  ·
                    have v2 : ¬P2 := (fun u => c12 u v9 v15 v19)
                    have v18 : P18 := Classical.byContradiction (fun u => c30 v3 v13 u v19)
                    have v16 : P16 := Classical.byContradiction (fun u => c20 v3 v4 u v18)
                    have v20 : ¬P20 := (fun u => c34 v4 v9 v16 u)
                    exact c71 v7 v9 v19 v20
                  ·
                    have v18 : ¬P18 := (fun u => c31 v3 v13 u v19)
                    have v16 : ¬P16 := (fun u => c21 v3 v4 u v18)
                    have v20 : P20 := Classical.byContradiction (fun u => c35 v4 v9 v16 u)
                    exact c70 v7 v9 v19 v20
                ·
                  have v11 : P11 := Classical.byContradiction (fun u => c89 v3 v10 u v12 v14)
                  have v2 : P2 := Classical.byContradiction (fun u => c91 u v3 v10 v12 v14)
                  have v19 : ¬P19 := (fun u => c12 v2 v9 v15 u)
                  have v18 : ¬P18 := (fun u => c16 v2 v13 v15 u)
                  have v16 : ¬P16 := (fun u => c38 v4 v11 u v18)
                  have v20 : P20 := Classical.byContradiction (fun u => c35 v4 v9 v16 u)
                  exact c70 v7 v9 v19 v20
              ·
                have v8 : P8 := Classical.byContradiction (fun u => c92 v6 u v9 v12 v14)
                have v11 : P11 := Classical.byContradiction (fun u => c98 v6 v9 v10 u v14)
                by_cases v3 : P3
                ·
                  by_cases v18 : P18
                  ·
                    have v2 : ¬P2 := (fun u => c16 u v13 v15 v18)
                    have v16 : P16 := Classical.byContradiction (fun u => c20 v3 v4 u v18)
                    have v19 : P19 := Classical.byContradiction (fun u => c31 v3 v13 v18 u)
                    have v17 : P17 := Classical.byContradiction (fun u => c22 v3 v8 u v19)
                    have v20 : ¬P20 := (fun u => c40 v4 v11 v16 u)
                    exact c69 v7 v8 v17 v20
                  ·
                    have v16 : ¬P16 := (fun u => c21 v3 v4 u v18)
                    have v19 : ¬P19 := (fun u => c30 v3 v13 v18 u)
                    have v17 : ¬P17 := (fun u => c23 v3 v8 u v19)
                    have v20 : P20 := Classical.byContradiction (fun u => c41 v4 v11 v16 u)
                    exact c68 v7 v8 v17 v20
                ·
                  have v2 : P2 := Classical.byContradiction (fun u => c91 u v3 v10 v12 v14)
                  have v18 : ¬P18 := (fun u => c16 v2 v13 v15 u)
                  have v19 : ¬P19 := (fun u => c18 v2 v13 v15 u)
                  have v16 : ¬P16 := (fun u => c38 v4 v11 u v18)
                  have v20 : P20 := Classical.byContradiction (fun u => c41 v4 v11 v16 u)
                  have v17 : ¬P17 := (fun u => c67 v7 v8 u v19)
                  exact c68 v7 v8 v17 v20
  ·
    by_cases v6 : P6
    ·
      by_cases v16 : P16
      ·
        have v1 : ¬P1 := (fun u => c0 u v6 v15 v16)
        have v9 : ¬P9 := (fun u => c59 v6 u v15 v16)
        by_cases v5 : P5
        ·
          by_cases v3 : P3
          ·
            by_cases v18 : P18
            ·
              by_cases v17 : P17
              ·
                have v10 : ¬P10 := (fun u => c44 v5 u v15 v17)
                have v14 : ¬P14 := (fun u => c52 v5 u v15 v17)
                have v11 : P11 := Classical.byContradiction (fun u => c99 v1 v9 v10 u v14)
                have v20 : ¬P20 := (fun u => c50 v5 v11 v18 u)
                have v8 : ¬P8 := (fun u => c43 v5 u v17 v20)
                exact c103 v1 v8 v9 v10 v14
              ·
                have v12 : ¬P12 := (fun u => c25 v3 u v16 v17)
                have v14 : ¬P14 := (fun u => c33 v3 u v16 v17)
                have v13 : P13 := Classical.byContradiction (fun u => c85 v1 v9 v12 u v14)
                have v19 : P19 := Classical.byContradiction (fun u => c31 v3 v13 v18 u)
                have v8 : ¬P8 := (fun u => c22 v3 u v17 v19)
                exact c93 v1 v8 v9 v12 v14
            ·
              have v2 : ¬P2 := (fun u => c11 u v5 v15 v18)
              have v4 : ¬P4 := (fun u => c21 v3 u v16 v18)
              have v12 : ¬P12 := (fun u => c27 v3 u v16 v18)
              have v10 : ¬P10 := (fun u => c46 v5 u v15 v18)
              by_cases v8 : P8
              ·
                by_cases v17 : P17
                ·
                  have v19 : P19 := Classical.byContradiction (fun u => c23 v3 v8 v17 u)
                  have v13 : ¬P13 := (fun u => c30 v3 u v18 v19)
                  have v20 : P20 := Classical.byContradiction (fun u => c43 v5 v8 v17 u)
                  have v14 : ¬P14 := (fun u => c52 v5 u v15 v17)
                  exact c83 v2 v10 v12 v13 v14
                ·
                  have v19 : ¬P19 := (fun u => c22 v3 v8 v17 u)
                  have v14 : ¬P14 := (fun u => c33 v3 u v16 v17)
                  have v20 : ¬P20 := (fun u => c42 v5 v8 v17 u)
                  have v11 : ¬P11 := (fun u => c51 v5 u v18 v20)
                  exact c88 v4 v10 v11 v12 v14
              ·
                have v14 : P14 := Classical.byContradiction (fun u => c93 v1 v8 v9 v12 u)
                have v17 : P17 := Classical.byContradiction (fun u => c33 v3 v14 v16 u)
                exact c52 v5 v14 v15 v17
          ·
            by_cases v10 : P10
            ·
              have v17 : ¬P17 := (fun u => c44 v5 v10 v15 u)
              have v18 : P18 := Classical.byContradiction (fun u => c46 v5 v10 v15 u)
              have v20 : ¬P20 := (fun u => c48 v5 v10 v15 u)
              by_cases v12 : P12
              ·
                by_cases v19 : P19
                ·
                  have v8 : ¬P8 := (fun u => c55 v6 u v19 v20)
                  have v7 : ¬P7 := (fun u => c74 u v12 v17 v19)
                  exact c173 v1 v3 v7 v8 v9
                ·
                  have v2 : ¬P2 := (fun u => c15 u v12 v18 v19)
                  have v13 : ¬P13 := (fun u => c65 v6 u v15 v19)
                  exact c131 v1 v2 v3 v9 v13
              ·
                have v13 : P13 := Classical.byContradiction (fun u => c117 v1 v3 v9 v12 u)
                have v19 : P19 := Classical.byContradiction (fun u => c65 v6 v13 v15 u)
                have v8 : ¬P8 := (fun u => c55 v6 u v19 v20)
                exact c143 v1 v3 v8 v9 v12
            ·
              by_cases v8 : P8
              ·
                by_cases v11 : P11
                ·
                  have v20 : ¬P20 := (fun u => c62 v6 v11 v16 u)
                  have v17 : ¬P17 := (fun u => c43 v5 v8 u v20)
                  have v18 : P18 := Classical.byContradiction (fun u => c51 v5 v11 u v20)
                  have v19 : ¬P19 := (fun u => c55 v6 v8 u v20)
                  have v13 : ¬P13 := (fun u => c65 v6 u v15 v19)
                  have v12 : P12 := Classical.byContradiction (fun u => c117 v1 v3 v9 u v13)
                  have v2 : ¬P2 := (fun u => c15 u v12 v18 v19)
                  exact c131 v1 v2 v3 v9 v13
                ·
                  have v14 : P14 := Classical.byContradiction (fun u => c99 v1 v9 v10 v11 u)
                  have v17 : ¬P17 := (fun u => c52 v5 v14 v15 u)
                  have v20 : ¬P20 := (fun u => c42 v5 v8 v17 u)
                  have v19 : ¬P19 := (fun u => c55 v6 v8 u v20)
                  have v13 : ¬P13 := (fun u => c65 v6 u v15 v19)
                  have v12 : P12 := Classical.byContradiction (fun u => c113 v3 v9 v11 u v13)
                  have v2 : P2 := Classical.byContradiction (fun u => c123 u v9 v10 v11 v13)
                  have v18 : P18 := Classical.byContradiction (fun u => c11 v2 v5 v15 u)
                  exact c15 v2 v12 v18 v19
              ·
                have v14 : P14 := Classical.byContradiction (fun u => c103 v1 v8 v9 v10 u)
                have v17 : ¬P17 := (fun u => c52 v5 v14 v15 u)
                have v12 : P12 := Classical.byContradiction (fun u => c143 v1 v3 v8 v9 u)
                have v7 : P7 := Classical.byContradiction (fun u => c173 v1 v3 u v8 v9)
                have v19 : ¬P19 := (fun u => c74 v7 v12 v17 u)
                have v13 : ¬P13 := (fun u => c65 v6 u v15 v19)
                have v2 : P2 := Classical.byContradiction (fun u => c127 u v8 v9 v10 v13)
                have v18 : P18 := Classical.byContradiction (fun u => c11 v2 v5 v15 u)
                exact c15 v2 v12 v18 v19
        ·
          by_cases v3 : P3
          ·
            by_cases v12 : P12
            ·
              have v17 : P17 := Classical.byContradiction (fun u => c25 v3 v12 v16 u)
              have v18 : P18 := Classical.byContradiction (fun u => c27 v3 v12 v16 u)
              have v19 : P19 := Classical.byContradiction (fun u => c29 v3 v12 v16 u)
              by_cases v10 : P10
              ·
                by_cases v20 : P20
                ·
                  have v4 : ¬P4 := (fun u => c36 u v10 v18 v20)
                  have v11 : ¬P11 := (fun u => c62 v6 u v16 v20)
                  exact c159 v1 v4 v5 v9 v11
                ·
                  have v8 : ¬P8 := (fun u => c55 v6 u v19 v20)
                  have v7 : ¬P7 := (fun u => c73 u v10 v17 v20)
                  exact c172 v1 v5 v7 v8 v9
              ·
                have v11 : P11 := Classical.byContradiction (fun u => c151 v1 v5 v9 v10 u)
                have v20 : ¬P20 := (fun u => c62 v6 v11 v16 u)
                have v8 : ¬P8 := (fun u => c55 v6 u v19 v20)
                exact c165 v1 v5 v8 v9 v10
            ·
              by_cases v8 : P8
              ·
                by_cases v13 : P13
                ·
                  have v19 : P19 := Classical.byContradiction (fun u => c65 v6 v13 v15 u)
                  have v17 : P17 := Classical.byContradiction (fun u => c22 v3 v8 u v19)
                  have v18 : P18 := Classical.byContradiction (fun u => c30 v3 v13 u v19)
                  have v20 : P20 := Classical.byContradiction (fun u => c55 v6 v8 v19 u)
                  have v11 : ¬P11 := (fun u => c62 v6 u v16 v20)
                  have v10 : P10 := Classical.byContradiction (fun u => c151 v1 v5 v9 u v11)
                  have v4 : ¬P4 := (fun u => c36 u v10 v18 v20)
                  exact c159 v1 v4 v5 v9 v11
                ·
                  have v14 : P14 := Classical.byContradiction (fun u => c85 v1 v9 v12 v13 u)
                  have v17 : P17 := Classical.byContradiction (fun u => c33 v3 v14 v16 u)
                  have v19 : P19 := Classical.byContradiction (fun u => c23 v3 v8 v17 u)
                  have v20 : P20 := Classical.byContradiction (fun u => c55 v6 v8 v19 u)
                  have v11 : ¬P11 := (fun u => c62 v6 u v16 v20)
                  have v4 : P4 := Classical.byContradiction (fun u => c112 u v9 v11 v12 v13)
                  have v18 : P18 := Classical.byContradiction (fun u => c21 v3 v4 v16 u)
                  have v10 : ¬P10 := (fun u => c36 v4 u v18 v20)
                  exact c122 v5 v9 v10 v11 v13
              ·
                have v14 : P14 := Classical.byContradiction (fun u => c93 v1 v8 v9 v12 u)
                have v17 : P17 := Classical.byContradiction (fun u => c33 v3 v14 v16 u)
                have v10 : P10 := Classical.byContradiction (fun u => c165 v1 v5 v8 v9 u)
                have v7 : P7 := Classical.byContradiction (fun u => c172 v1 v5 u v8 v9)
                have v20 : P20 := Classical.byContradiction (fun u => c73 v7 v10 v17 u)
                have v11 : ¬P11 := (fun u => c62 v6 u v16 v20)
                have v4 : P4 := Classical.byContradiction (fun u => c138 u v8 v9 v11 v12)
                have v18 : P18 := Classical.byContradiction (fun u => c21 v3 v4 v16 u)
                exact c36 v4 v10 v18 v20
          ·
            by_cases v13 : P13
            ·
              have v19 : P19 := Classical.byContradiction (fun u => c65 v6 v13 v15 u)
              by_cases v10 : P10
              ·
                have v18 : P18 := Classical.byContradiction (fun u => c79 v10 v13 v15 u)
                by_cases v8 : P8
                ·
                  have v20 : P20 := Classical.byContradiction (fun u => c55 v6 v8 v19 u)
                  have v4 : ¬P4 := (fun u => c36 u v10 v18 v20)
                  have v11 : ¬P11 := (fun u => c62 v6 u v16 v20)
                  exact c159 v1 v4 v5 v9 v11
                ·
                  have v12 : P12 := Classical.byContradiction (fun u => c143 v1 v3 v8 v9 u)
                  have v7 : P7 := Classical.byContradiction (fun u => c172 v1 v5 u v8 v9)
                  have v17 : P17 := Classical.byContradiction (fun u => c74 v7 v12 u v19)
                  have v20 : P20 := Classical.byContradiction (fun u => c73 v7 v10 v17 u)
                  have v4 : ¬P4 := (fun u => c36 u v10 v18 v20)
                  have v11 : ¬P11 := (fun u => c62 v6 u v16 v20)
                  exact c159 v1 v4 v5 v9 v11
              ·
                have v11 : P11 := Classical.byContradiction (fun u => c151 v1 v5 v9 v10 u)
                have v20 : ¬P20 := (fun u => c62 v6 v11 v16 u)
                have v8 : ¬P8 := (fun u => c55 v6 u v19 v20)
                exact c165 v1 v5 v8 v9 v10
            ·
              have v12 : P12 := Classical.byContradiction (fun u => c117 v1 v3 v9 u v13)
              have v2 : P2 := Classical.byContradiction (fun u => c131 v1 u v3 v9 v13)
              by_cases v11 : P11
              ·
                have v20 : ¬P20 := (fun u => c62 v6 v11 v16 u)
                have v18 : P18 := Classical.byContradiction (fun u => c81 v11 v12 v16 u)
                have v19 : P19 := Classical.byContradiction (fun u => c15 v2 v12 v18 u)
                have v8 : ¬P8 := (fun u => c55 v6 u v19 v20)
                have v10 : P10 := Classical.byContradiction (fun u => c126 v5 v8 v9 u v13)
                have v7 : P7 := Classical.byContradiction (fun u => c128 v5 u v8 v9 v13)
                have v17 : ¬P17 := (fun u => c73 v7 v10 u v20)
                exact c74 v7 v12 v17 v19
              ·
                have v10 : P10 := Classical.byContradiction (fun u => c122 v5 v9 u v11 v13)
                have v4 : P4 := Classical.byContradiction (fun u => c124 u v5 v9 v11 v13)
                by_cases v7 : P7
                ·
                  by_cases v19 : P19
                  ·
                    have v18 : P18 := Classical.byContradiction (fun u => c14 v2 v12 u v19)
                    have v20 : ¬P20 := (fun u => c36 v4 v10 v18 u)
                    have v8 : ¬P8 := (fun u => c55 v6 u v19 v20)
                    have v17 : ¬P17 := (fun u => c73 v7 v10 u v20)
                    exact c74 v7 v12 v17 v19
                  ·
                    have v18 : ¬P18 := (fun u => c15 v2 v12 u v19)
                    have v20 : P20 := Classical.byContradiction (fun u => c37 v4 v10 v18 u)
                    have v8 : ¬P8 := (fun u => c54 v6 u v19 v20)
                    have v17 : P17 := Classical.byContradiction (fun u => c72 v7 v10 u v20)
                    exact c75 v7 v12 v17 v19
                ·
                  have v8 : P8 := Classical.byContradiction (fun u => c128 v5 v7 u v9 v13)
                  by_cases v18 : P18
                  ·
                    have v19 : P19 := Classical.byContradiction (fun u => c15 v2 v12 v18 u)
                    have v20 : ¬P20 := (fun u => c36 v4 v10 v18 u)
                    exact c55 v6 v8 v19 v20
                  ·
                    have v19 : ¬P19 := (fun u => c14 v2 v12 v18 u)
                    have v20 : P20 := Classical.byContradiction (fun u => c37 v4 v10 v18 u)
                    exact c54 v6 v8 v19 v20
      ·
        by_cases v19 : P19
        ·
          by_cases v12 : P12
          ·
            have v3 : ¬P3 := (fun u => c28 u v12 v16 v19)
            by_cases v20 : P20
            ·
              by_cases v10 : P10
              ·
                have v5 : ¬P5 := (fun u => c48 u v10 v15 v20)
                by_cases v17 : P17
                ·
                  have v1 : ¬P1 := (fun u => c2 u v10 v15 v17)
                  by_cases v18 : P18
                  ·
                    have v4 : ¬P4 := (fun u => c36 u v10 v18 v20)
                    have v11 : ¬P11 := (fun u => c80 u v12 v16 v18)
                    exact c163 v1 v3 v4 v5 v11
                  ·
                    have v2 : ¬P2 := (fun u => c14 u v12 v18 v19)
                    have v13 : ¬P13 := (fun u => c79 v10 u v15 v18)
                    exact c135 v1 v2 v3 v5 v13
                ·
                  have v7 : ¬P7 := (fun u => c72 u v10 v17 v20)
                  by_cases v18 : P18
                  ·
                    have v4 : ¬P4 := (fun u => c36 u v10 v18 v20)
                    have v11 : ¬P11 := (fun u => c80 u v12 v16 v18)
                    exact c161 v3 v4 v5 v7 v11
                  ·
                    have v2 : ¬P2 := (fun u => c14 u v12 v18 v19)
                    have v13 : ¬P13 := (fun u => c79 v10 u v15 v18)
                    exact c133 v2 v3 v5 v7 v13
              ·
                by_cases v5 : P5
                ·
                  by_cases v17 : P17
                  ·
                    have v1 : ¬P1 := (fun u => c4 u v12 v16 v17)
                    have v14 : ¬P14 := (fun u => c52 v5 u v15 v17)
                    have v11 : P11 := Classical.byContradiction (fun u => c101 v1 v3 v10 u v14)
                    have v18 : ¬P18 := (fun u => c50 v5 v11 u v20)
                    have v2 : ¬P2 := (fun u => c11 u v5 v15 v18)
                    exact c107 v1 v2 v3 v10 v14
                  ·
                    have v8 : ¬P8 := (fun u => c42 v5 u v17 v20)
                    have v7 : ¬P7 := (fun u => c74 u v12 v17 v19)
                    have v11 : P11 := Classical.byContradiction (fun u => c152 v3 v7 v8 v10 u)
                    have v18 : ¬P18 := (fun u => c50 v5 v11 u v20)
                    have v2 : ¬P2 := (fun u => c11 u v5 v15 v18)
                    exact c167 v2 v3 v7 v8 v10
                ·
                  by_cases v1 : P1
                  ·
                    have v17 : ¬P17 := (fun u => c4 v1 v12 v16 u)
                    have v7 : ¬P7 := (fun u => c74 u v12 v17 v19)
                    have v11 : P11 := Classical.byContradiction (fun u => c153 v3 v5 v7 v10 u)
                    have v18 : ¬P18 := (fun u => c80 v11 v12 v16 u)
                    have v2 : ¬P2 := (fun u => c14 u v12 v18 v19)
                    exact c169 v2 v3 v5 v7 v10
                  ·
                    have v11 : P11 := Classical.byContradiction (fun u => c155 v1 v3 v5 v10 u)
                    have v18 : ¬P18 := (fun u => c80 v11 v12 v16 u)
                    have v2 : ¬P2 := (fun u => c14 u v12 v18 v19)
                    exact c171 v1 v2 v3 v5 v10
            ·
              have v8 : ¬P8 := (fun u => c55 v6 u v19 v20)
              have v9 : ¬P9 := (fun u => c61 v6 u v15 v20)
              have v11 : ¬P11 := (fun u => c63 v6 u v16 v20)
              have v7 : P7 := Classical.byContradiction (fun u => c156 v3 u v8 v9 v11)
              have v17 : P17 := Classical.byContradiction (fun u => c74 v7 v12 u v19)
              have v1 : ¬P1 := (fun u => c4 u v12 v16 v17)
              have v10 : ¬P10 := (fun u => c73 v7 u v17 v20)
              have v14 : P14 := Classical.byContradiction (fun u => c99 v1 v9 v10 v11 u)
              have v5 : ¬P5 := (fun u => c52 u v14 v15 v17)
              exact c151 v1 v5 v9 v10 v11
          ·
            by_cases v10 : P10
            ·
              by_cases v20 : P20
              ·
                have v5 : ¬P5 := (fun u => c48 u v10 v15 v20)
                by_cases v3 : P3
                ·
                  by_cases v17 : P17
                  ·
                    have v1 : ¬P1 := (fun u => c2 u v10 v15 v17)
                    have v14 : ¬P14 := (fun u => c32 v3 u v16 v17)
                    have v13 : P13 := Classical.byContradiction (fun u => c87 v1 v5 v12 u v14)
                    have v18 : P18 := Classical.byContradiction (fun u => c30 v3 v13 u v19)
                    have v4 : ¬P4 := (fun u => c20 v3 u v16 v18)
                    exact c97 v1 v4 v5 v12 v14
                  ·
                    have v8 : ¬P8 := (fun u => c22 v3 u v17 v19)
                    have v7 : ¬P7 := (fun u => c72 u v10 v17 v20)
                    have v13 : P13 := Classical.byContradiction (fun u => c118 v5 v7 v8 v12 u)
                    have v18 : P18 := Classical.byContradiction (fun u => c30 v3 v13 u v19)
                    have v4 : ¬P4 := (fun u => c20 v3 u v16 v18)
                    exact c145 v4 v5 v7 v8 v12
                ·
                  by_cases v1 : P1
                  ·
                    have v17 : ¬P17 := (fun u => c2 v1 v10 v15 u)
                    have v7 : ¬P7 := (fun u => c72 u v10 v17 v20)
                    have v13 : P13 := Classical.byContradiction (fun u => c119 v3 v5 v7 v12 u)
                    have v18 : P18 := Classical.byContradiction (fun u => c79 v10 v13 v15 u)
                    have v4 : ¬P4 := (fun u => c36 u v10 v18 v20)
                    exact c147 v3 v4 v5 v7 v12
                  ·
                    have v13 : P13 := Classical.byContradiction (fun u => c121 v1 v3 v5 v12 u)
                    have v18 : P18 := Classical.byContradiction (fun u => c79 v10 v13 v15 u)
                    have v4 : ¬P4 := (fun u => c36 u v10 v18 v20)
                    exact c149 v1 v3 v4 v5 v12
              ·
                have v8 : ¬P8 := (fun u => c55 v6 u v19 v20)
                have v9 : ¬P9 := (fun u => c61 v6 u v15 v20)
                have v11 : ¬P11 := (fun u => c63 v6 u v16 v20)
                have v4 : P4 := Classical.byContradiction (fun u => c138 u v8 v9 v11 v12)
                have v18 : P18 := Classical.byContradiction (fun u => c37 v4 v10 u v20)
                have v3 : ¬P3 := (fun u => c20 u v4 v16 v18)
                exact c139 v3 v8 v9 v11 v12
            ·
              by_cases v8 : P8
              ·
                have v20 : P20 := Classical.byContradiction (fun u => c55 v6 v8 v19 u)
                by_cases v5 : P5
                ·
                  have v17 : P17 := Classical.byContradiction (fun u => c42 v5 v8 u v20)
                  have v14 : ¬P14 := (fun u => c52 v5 u v15 v17)
                  by_cases v11 : P11
                  ·
                    have v18 : ¬P18 := (fun u => c50 v5 v11 u v20)
                    have v2 : ¬P2 := (fun u => c11 u v5 v15 v18)
                    have v13 : P13 := Classical.byContradiction (fun u => c83 v2 v10 v12 u v14)
                    have v3 : ¬P3 := (fun u => c30 u v13 v18 v19)
                    exact c91 v2 v3 v10 v12 v14
                  ·
                    have v4 : P4 := Classical.byContradiction (fun u => c88 u v10 v11 v12 v14)
                    have v3 : P3 := Classical.byContradiction (fun u => c89 u v10 v11 v12 v14)
                    have v18 : ¬P18 := (fun u => c20 v3 v4 v16 u)
                    have v2 : ¬P2 := (fun u => c11 u v5 v15 v18)
                    have v13 : ¬P13 := (fun u => c30 v3 u v18 v19)
                    exact c83 v2 v10 v12 v13 v14
                ·
                  by_cases v3 : P3
                  ·
                    have v17 : P17 := Classical.byContradiction (fun u => c22 v3 v8 u v19)
                    have v14 : ¬P14 := (fun u => c32 v3 u v16 v17)
                    have v13 : P13 := Classical.byContradiction (fun u => c82 v5 v10 v12 u v14)
                    have v18 : P18 := Classical.byContradiction (fun u => c30 v3 v13 u v19)
                    have v4 : ¬P4 := (fun u => c20 v3 u v16 v18)
                    exact c90 v4 v5 v10 v12 v14
                  ·
                    by_cases v1 : P1
                    ·
                      by_cases v7 : P7
                      ·
                        have v17 : P17 := Classical.byContradiction (fun u => c66 v7 v8 u v19)
                        have v14 : ¬P14 := (fun u => c8 v1 u v15 v17)
                        have v13 : P13 := Classical.byContradiction (fun u => c82 v5 v10 v12 u v14)
                        have v11 : P11 := Classical.byContradiction (fun u => c89 v3 v10 u v12 v14)
                        have v4 : P4 := Classical.byContradiction (fun u => c90 u v5 v10 v12 v14)
                        have v18 : ¬P18 := (fun u => c39 v4 v11 v16 u)
                        have v2 : ¬P2 := (fun u => c17 u v13 v15 v18)
                        exact c91 v2 v3 v10 v12 v14
                      ·
                        have v13 : P13 := Classical.byContradiction (fun u => c119 v3 v5 v7 v12 u)
                        have v4 : P4 := Classical.byContradiction (fun u => c147 v3 u v5 v7 v12)
                        have v11 : P11 := Classical.byContradiction (fun u => c153 v3 v5 v7 v10 u)
                        have v18 : ¬P18 := (fun u => c39 v4 v11 v16 u)
                        have v2 : ¬P2 := (fun u => c17 u v13 v15 v18)
                        exact c169 v2 v3 v5 v7 v10
                    ·
                      have v13 : P13 := Classical.byContradiction (fun u => c121 v1 v3 v5 v12 u)
                      have v4 : P4 := Classical.byContradiction (fun u => c149 v1 v3 u v5 v12)
                      have v11 : P11 := Classical.byContradiction (fun u => c155 v1 v3 v5 v10 u)
                      have v18 : ¬P18 := (fun u => c39 v4 v11 v16 u)
                      have v2 : ¬P2 := (fun u => c17 u v13 v15 v18)
                      exact c171 v1 v2 v3 v5 v10
              ·
                by_cases v5 : P5
                ·
                  by_cases v11 : P11
                  ·
                    have v20 : P20 := Classical.byContradiction (fun u => c63 v6 v11 v16 u)
                    have v18 : ¬P18 := (fun u => c50 v5 v11 u v20)
                    have v2 : ¬P2 := (fun u => c11 u v5 v15 v18)
                    have v13 : P13 := Classical.byContradiction (fun u => c115 v2 v8 v10 v12 u)
                    have v3 : ¬P3 := (fun u => c30 u v13 v18 v19)
                    exact c141 v2 v3 v8 v10 v12
                  ·
                    have v4 : P4 := Classical.byContradiction (fun u => c136 u v8 v10 v11 v12)
                    have v3 : P3 := Classical.byContradiction (fun u => c137 u v8 v10 v11 v12)
                    have v18 : ¬P18 := (fun u => c20 v3 v4 v16 u)
                    have v2 : ¬P2 := (fun u => c11 u v5 v15 v18)
                    have v13 : ¬P13 := (fun u => c30 v3 u v18 v19)
                    exact c115 v2 v8 v10 v12 v13
                ·
                  have v13 : P13 := Classical.byContradiction (fun u => c114 v5 v8 v10 v12 u)
                  have v4 : P4 := Classical.byContradiction (fun u => c140 u v5 v8 v10 v12)
                  by_cases v3 : P3
                  ·
                    have v18 : ¬P18 := (fun u => c20 v3 v4 v16 u)
                    exact c30 v3 v13 v18 v19
                  ·
                    have v11 : P11 := Classical.byContradiction (fun u => c137 v3 v8 v10 u v12)
                    have v18 : ¬P18 := (fun u => c39 v4 v11 v16 u)
                    have v2 : ¬P2 := (fun u => c17 u v13 v15 v18)
                    exact c141 v2 v3 v8 v10 v12
        ·
          have v9 : ¬P9 := (fun u => c57 v6 u v15 v19)
          have v13 : ¬P13 := (fun u => c65 v6 u v15 v19)
          by_cases v5 : P5
          ·
            by_cases v17 : P17
            ·
              have v10 : ¬P10 := (fun u => c44 v5 u v15 v17)
              have v14 : ¬P14 := (fun u => c52 v5 u v15 v17)
              by_cases v12 : P12
              ·
                have v1 : ¬P1 := (fun u => c4 u v12 v16 v17)
                have v3 : ¬P3 := (fun u => c24 u v12 v16 v17)
                have v7 : ¬P7 := (fun u => c75 u v12 v17 v19)
                have v11 : P11 := Classical.byContradiction (fun u => c99 v1 v9 v10 u v14)
                have v20 : P20 := Classical.byContradiction (fun u => c63 v6 v11 v16 u)
                have v18 : ¬P18 := (fun u => c50 v5 v11 u v20)
                have v2 : ¬P2 := (fun u => c11 u v5 v15 v18)
                exact c107 v1 v2 v3 v10 v14
              ·
                have v2 : P2 := Classical.byContradiction (fun u => c83 u v10 v12 v13 v14)
                have v18 : P18 := Classical.byContradiction (fun u => c11 v2 v5 v15 u)
                have v1 : P1 := Classical.byContradiction (fun u => c85 u v9 v12 v13 v14)
                by_cases v11 : P11
                ·
                  have v4 : ¬P4 := (fun u => c39 u v11 v16 v18)
                  have v20 : ¬P20 := (fun u => c50 v5 v11 v18 u)
                  exact c63 v6 v11 v16 v20
                ·
                  have v4 : P4 := Classical.byContradiction (fun u => c88 u v10 v11 v12 v14)
                  have v3 : ¬P3 := (fun u => c20 u v4 v16 v18)
                  exact c89 v3 v10 v11 v12 v14
            ·
              by_cases v11 : P11
              ·
                have v20 : P20 := Classical.byContradiction (fun u => c63 v6 v11 v16 u)
                have v8 : ¬P8 := (fun u => c42 v5 u v17 v20)
                have v10 : ¬P10 := (fun u => c48 v5 u v15 v20)
                have v18 : ¬P18 := (fun u => c50 v5 v11 u v20)
                have v2 : ¬P2 := (fun u => c11 u v5 v15 v18)
                exact c127 v2 v8 v9 v10 v13
              ·
                by_cases v10 : P10
                ·
                  have v18 : P18 := Classical.byContradiction (fun u => c46 v5 v10 v15 u)
                  have v20 : ¬P20 := (fun u => c48 v5 v10 v15 u)
                  by_cases v12 : P12
                  ·
                    have v2 : ¬P2 := (fun u => c15 u v12 v18 v19)
                    have v3 : ¬P3 := (fun u => c26 u v12 v16 v18)
                    exact c125 v2 v3 v9 v11 v13
                  ·
                    have v4 : P4 := Classical.byContradiction (fun u => c112 u v9 v11 v12 v13)
                    have v3 : ¬P3 := (fun u => c20 u v4 v16 v18)
                    exact c113 v3 v9 v11 v12 v13
                ·
                  have v2 : P2 := Classical.byContradiction (fun u => c123 u v9 v10 v11 v13)
                  have v18 : P18 := Classical.byContradiction (fun u => c11 v2 v5 v15 u)
                  have v12 : ¬P12 := (fun u => c15 v2 u v18 v19)
                  have v4 : P4 := Classical.byContradiction (fun u => c112 u v9 v11 v12 v13)
                  have v3 : ¬P3 := (fun u => c20 u v4 v16 v18)
                  exact c113 v3 v9 v11 v12 v13
          ·
            by_cases v12 : P12
            ·
              by_cases v11 : P11
              ·
                have v20 : P20 := Classical.byContradiction (fun u => c63 v6 v11 v16 u)
                have v8 : ¬P8 := (fun u => c54 v6 u v19 v20)
                have v18 : ¬P18 := (fun u => c80 v11 v12 v16 u)
                have v10 : P10 := Classical.byContradiction (fun u => c126 v5 v8 v9 u v13)
                have v7 : P7 := Classical.byContradiction (fun u => c128 v5 u v8 v9 v13)
                have v17 : P17 := Classical.byContradiction (fun u => c72 v7 v10 u v20)
                exact c75 v7 v12 v17 v19
              ·
                have v10 : P10 := Classical.byContradiction (fun u => c122 v5 v9 u v11 v13)
                have v4 : P4 := Classical.byContradiction (fun u => c124 u v5 v9 v11 v13)
                by_cases v17 : P17
                ·
                  have v1 : ¬P1 := (fun u => c2 u v10 v15 v17)
                  have v3 : ¬P3 := (fun u => c24 u v12 v16 v17)
                  have v7 : ¬P7 := (fun u => c75 u v12 v17 v19)
                  have v2 : P2 := Classical.byContradiction (fun u => c125 u v3 v9 v11 v13)
                  have v18 : ¬P18 := (fun u => c15 v2 v12 u v19)
                  have v20 : P20 := Classical.byContradiction (fun u => c37 v4 v10 v18 u)
                  have v8 : ¬P8 := (fun u => c54 v6 u v19 v20)
                  exact c128 v5 v7 v8 v9 v13
                ·
                  by_cases v3 : P3
                  ·
                    have v18 : ¬P18 := (fun u => c20 v3 v4 v16 u)
                    have v20 : P20 := Classical.byContradiction (fun u => c37 v4 v10 v18 u)
                    have v8 : ¬P8 := (fun u => c54 v6 u v19 v20)
                    have v7 : ¬P7 := (fun u => c72 u v10 v17 v20)
                    exact c128 v5 v7 v8 v9 v13
                  ·
                    have v2 : P2 := Classical.byContradiction (fun u => c125 u v3 v9 v11 v13)
                    have v18 : ¬P18 := (fun u => c15 v2 v12 u v19)
                    have v20 : P20 := Classical.byContradiction (fun u => c37 v4 v10 v18 u)
                    have v8 : ¬P8 := (fun u => c54 v6 u v19 v20)
                    have v7 : ¬P7 := (fun u => c72 u v10 v17 v20)
                    exact c128 v5 v7 v8 v9 v13
            ·
              by_cases v8 : P8
              ·
                have v20 : ¬P20 := (fun u => c54 v6 v8 v19 u)
                have v11 : ¬P11 := (fun u => c63 v6 u v16 v20)
                have v4 : P4 := Classical.byContradiction (fun u => c112 u v9 v11 v12 v13)
                have v3 : P3 := Classical.byContradiction (fun u => c113 u v9 v11 v12 v13)
                have v18 : ¬P18 := (fun u => c20 v3 v4 v16 u)
                have v17 : ¬P17 := (fun u => c23 v3 v8 u v19)
                have v10 : ¬P10 := (fun u => c37 v4 u v18 v20)
                exact c122 v5 v9 v10 v11 v13
              ·
                have v10 : P10 := Classical.byContradiction (fun u => c114 v5 v8 u v12 v13)
                have v7 : P7 := Classical.byContradiction (fun u => c118 v5 u v8 v12 v13)
                by_cases v1 : P1
                ·
                  have v17 : ¬P17 := (fun u => c2 v1 v10 v15 u)
                  have v20 : ¬P20 := (fun u => c72 v7 v10 v17 u)
                  have v11 : ¬P11 := (fun u => c63 v6 u v16 v20)
                  have v4 : P4 := Classical.byContradiction (fun u => c112 u v9 v11 v12 v13)
                  have v18 : P18 := Classical.byContradiction (fun u => c37 v4 v10 u v20)
                  have v3 : ¬P3 := (fun u => c20 u v4 v16 v18)
                  exact c113 v3 v9 v11 v12 v13
                ·
                  have v14 : P14 := Classical.byContradiction (fun u => c85 v1 v9 v12 v13 u)
                  have v3 : P3 := Classical.byContradiction (fun u => c117 v1 u v9 v12 v13)
                  have v17 : ¬P17 := (fun u => c32 v3 v14 v16 u)
                  have v20 : ¬P20 := (fun u => c72 v7 v10 v17 u)
                  have v11 : ¬P11 := (fun u => c63 v6 u v16 v20)
                  have v4 : P4 := Classical.byContradiction (fun u => c112 u v9 v11 v12 v13)
                  have v18 : ¬P18 := (fun u => c20 v3 v4 v16 u)
                  exact c37 v4 v10 v18 v20
    ·
      by_cases v10 : P10
      ·
        by_cases v5 : P5
        ·
          have v17 : ¬P17 := (fun u => c44 v5 v10 v15 u)
          have v18 : P18 := Classical.byContradiction (fun u => c46 v5 v10 v15 u)
          have v20 : ¬P20 := (fun u => c48 v5 v10 v15 u)
          by_cases v12 : P12
          ·
            by_cases v16 : P16
            ·
              have v1 : ¬P1 := (fun u => c5 u v12 v16 v17)
              have v3 : ¬P3 := (fun u => c25 u v12 v16 v17)
              by_cases v9 : P9
              ·
                have v14 : ¬P14 := (fun u => c76 v9 u v15 v16)
                have v7 : P7 := Classical.byContradiction (fun u => c109 v1 v3 v6 u v14)
                have v19 : ¬P19 := (fun u => c71 v7 v9 u v20)
                have v2 : ¬P2 := (fun u => c13 u v9 v15 v19)
                exact c111 v1 v2 v3 v6 v14
              ·
                have v7 : P7 := Classical.byContradiction (fun u => c175 v1 v3 v6 u v9)
                have v19 : ¬P19 := (fun u => c74 v7 v12 v17 u)
                have v2 : ¬P2 := (fun u => c15 u v12 v18 v19)
                exact c177 v1 v2 v3 v6 v9
            ·
              have v3 : ¬P3 := (fun u => c26 u v12 v16 v18)
              have v11 : ¬P11 := (fun u => c80 u v12 v16 v18)
              by_cases v9 : P9
              ·
                have v4 : ¬P4 := (fun u => c35 u v9 v16 v20)
                have v7 : P7 := Classical.byContradiction (fun u => c160 v3 v4 v6 u v11)
                have v19 : ¬P19 := (fun u => c71 v7 v9 u v20)
                have v2 : ¬P2 := (fun u => c13 u v9 v15 v19)
                exact c162 v2 v3 v4 v6 v11
              ·
                have v7 : P7 := Classical.byContradiction (fun u => c157 v3 v6 u v9 v11)
                have v19 : ¬P19 := (fun u => c74 v7 v12 v17 u)
                have v2 : ¬P2 := (fun u => c15 u v12 v18 v19)
                exact c158 v2 v3 v6 v9 v11
          ·
            by_cases v9 : P9
            ·
              by_cases v3 : P3
              ·
                by_cases v16 : P16
                ·
                  have v14 : ¬P14 := (fun u => c33 v3 u v16 v17)
                  by_cases v19 : P19
                  ·
                    have v8 : ¬P8 := (fun u => c22 v3 u v17 v19)
                    have v7 : ¬P7 := (fun u => c71 u v9 v19 v20)
                    exact c94 v6 v7 v8 v12 v14
                  ·
                    have v2 : ¬P2 := (fun u => c13 u v9 v15 v19)
                    have v13 : ¬P13 := (fun u => c31 v3 u v18 v19)
                    exact c86 v2 v6 v12 v13 v14
                ·
                  have v4 : ¬P4 := (fun u => c20 v3 u v16 v18)
                  by_cases v19 : P19
                  ·
                    have v8 : ¬P8 := (fun u => c22 v3 u v17 v19)
                    have v7 : ¬P7 := (fun u => c71 u v9 v19 v20)
                    exact c144 v4 v6 v7 v8 v12
                  ·
                    have v2 : ¬P2 := (fun u => c13 u v9 v15 v19)
                    have v13 : ¬P13 := (fun u => c31 v3 u v18 v19)
                    exact c120 v2 v4 v6 v12 v13
              ·
                by_cases v4 : P4
                ·
                  have v16 : P16 := Classical.byContradiction (fun u => c35 v4 v9 u v20)
                  have v14 : ¬P14 := (fun u => c76 v9 u v15 v16)
                  have v7 : P7 := Classical.byContradiction (fun u => c95 v3 v6 u v12 v14)
                  have v19 : ¬P19 := (fun u => c71 v7 v9 u v20)
                  have v2 : ¬P2 := (fun u => c13 u v9 v15 v19)
                  exact c96 v2 v3 v6 v12 v14
                ·
                  have v7 : P7 := Classical.byContradiction (fun u => c146 v3 v4 v6 u v12)
                  have v19 : ¬P19 := (fun u => c71 v7 v9 u v20)
                  have v2 : ¬P2 := (fun u => c13 u v9 v15 v19)
                  exact c148 v2 v3 v4 v6 v12
            ·
              by_cases v3 : P3
              ·
                by_cases v4 : P4
                ·
                  have v16 : P16 := Classical.byContradiction (fun u => c20 v3 v4 u v18)
                  have v14 : ¬P14 := (fun u => c33 v3 u v16 v17)
                  have v13 : P13 := Classical.byContradiction (fun u => c84 v6 v9 v12 u v14)
                  have v19 : P19 := Classical.byContradiction (fun u => c31 v3 v13 v18 u)
                  have v8 : ¬P8 := (fun u => c22 v3 u v17 v19)
                  exact c92 v6 v8 v9 v12 v14
                ·
                  have v13 : P13 := Classical.byContradiction (fun u => c116 v4 v6 v9 v12 u)
                  have v19 : P19 := Classical.byContradiction (fun u => c31 v3 v13 v18 u)
                  have v8 : ¬P8 := (fun u => c22 v3 u v17 v19)
                  exact c142 v4 v6 v8 v9 v12
              ·
                by_cases v4 : P4
                ·
                  by_cases v1 : P1
                  ·
                    by_cases v11 : P11
                    ·
                      have v16 : P16 := Classical.byContradiction (fun u => c39 v4 v11 u v18)
                      have v14 : ¬P14 := (fun u => c6 v1 u v15 v16)
                      have v13 : P13 := Classical.byContradiction (fun u => c84 v6 v9 v12 u v14)
                      have v8 : P8 := Classical.byContradiction (fun u => c92 v6 u v9 v12 v14)
                      have v7 : P7 := Classical.byContradiction (fun u => c95 v3 v6 u v12 v14)
                      have v19 : ¬P19 := (fun u => c66 v7 v8 v17 u)
                      have v2 : ¬P2 := (fun u => c19 u v13 v15 v19)
                      exact c96 v2 v3 v6 v12 v14
                    ·
                      have v13 : P13 := Classical.byContradiction (fun u => c113 v3 v9 v11 v12 u)
                      have v8 : P8 := Classical.byContradiction (fun u => c139 v3 u v9 v11 v12)
                      have v7 : P7 := Classical.byContradiction (fun u => c157 v3 v6 u v9 v11)
                      have v19 : ¬P19 := (fun u => c66 v7 v8 v17 u)
                      have v2 : ¬P2 := (fun u => c19 u v13 v15 v19)
                      exact c158 v2 v3 v6 v9 v11
                  ·
                    have v13 : P13 := Classical.byContradiction (fun u => c117 v1 v3 v9 v12 u)
                    have v8 : P8 := Classical.byContradiction (fun u => c143 v1 v3 u v9 v12)
                    have v7 : P7 := Classical.byContradiction (fun u => c175 v1 v3 v6 u v9)
                    have v19 : ¬P19 := (fun u => c66 v7 v8 v17 u)
                    have v2 : ¬P2 := (fun u => c19 u v13 v15 v19)
                    exact c177 v1 v2 v3 v6 v9
                ·
                  have v13 : P13 := Classical.byContradiction (fun u => c116 v4 v6 v9 v12 u)
                  have v8 : P8 := Classical.byContradiction (fun u => c142 v4 v6 u v9 v12)
                  have v7 : P7 := Classical.byContradiction (fun u => c146 v3 v4 v6 u v12)
                  have v19 : ¬P19 := (fun u => c66 v7 v8 v17 u)
                  have v2 : ¬P2 := (fun u => c19 u v13 v15 v19)
                  exact c148 v2 v3 v4 v6 v12
        ·
          by_cases v12 : P12
          ·
            by_cases v16 : P16
            ·
              by_cases v3 : P3
              ·
                have v17 : P17 := Classical.byContradiction (fun u => c25 v3 v12 v16 u)
                have v1 : ¬P1 := (fun u => c2 u v10 v15 v17)
                have v18 : P18 := Classical.byContradiction (fun u => c27 v3 v12 v16 u)
                have v19 : P19 := Classical.byContradiction (fun u => c29 v3 v12 v16 u)
                by_cases v9 : P9
                ·
                  have v14 : ¬P14 := (fun u => c76 v9 u v15 v16)
                  have v7 : P7 := Classical.byContradiction (fun u => c108 v1 v5 v6 u v14)
                  have v20 : P20 := Classical.byContradiction (fun u => c71 v7 v9 v19 u)
                  have v4 : ¬P4 := (fun u => c34 u v9 v16 v20)
                  exact c110 v1 v4 v5 v6 v14
                ·
                  have v7 : P7 := Classical.byContradiction (fun u => c174 v1 v5 v6 u v9)
                  have v20 : P20 := Classical.byContradiction (fun u => c73 v7 v10 v17 u)
                  have v4 : ¬P4 := (fun u => c36 u v10 v18 v20)
                  exact c176 v1 v4 v5 v6 v9
              ·
                by_cases v1 : P1
                ·
                  have v17 : ¬P17 := (fun u => c2 v1 v10 v15 u)
                  exact c5 v1 v12 v16 v17
                ·
                  by_cases v7 : P7
                  ·
                    by_cases v2 : P2
                    ·
                      by_cases v19 : P19
                      ·
                        have v18 : P18 := Classical.byContradiction (fun u => c14 v2 v12 u v19)
                        have v17 : P17 := Classical.byContradiction (fun u => c74 v7 v12 u v19)
                        have v20 : P20 := Classical.byContradiction (fun u => c73 v7 v10 v17 u)
                        have v4 : ¬P4 := (fun u => c36 u v10 v18 v20)
                        have v14 : P14 := Classical.byContradiction (fun u => c110 v1 v4 v5 v6 u)
                        have v9 : ¬P9 := (fun u => c76 u v14 v15 v16)
                        exact c176 v1 v4 v5 v6 v9
                      ·
                        have v9 : ¬P9 := (fun u => c13 v2 u v15 v19)
                        have v18 : ¬P18 := (fun u => c15 v2 v12 u v19)
                        have v13 : ¬P13 := (fun u => c17 v2 u v15 v18)
                        have v17 : ¬P17 := (fun u => c75 v7 v12 u v19)
                        have v20 : ¬P20 := (fun u => c72 v7 v10 v17 u)
                        have v4 : ¬P4 := (fun u => c37 u v10 v18 v20)
                        exact c130 v4 v5 v6 v9 v13
                    ·
                      have v14 : P14 := Classical.byContradiction (fun u => c111 v1 v2 v3 v6 u)
                      have v9 : ¬P9 := (fun u => c76 u v14 v15 v16)
                      exact c177 v1 v2 v3 v6 v9
                  ·
                    have v14 : P14 := Classical.byContradiction (fun u => c108 v1 v5 v6 v7 u)
                    have v9 : ¬P9 := (fun u => c76 u v14 v15 v16)
                    exact c174 v1 v5 v6 v7 v9
            ·
              by_cases v3 : P3
              ·
                have v17 : ¬P17 := (fun u => c24 v3 v12 v16 u)
                have v18 : ¬P18 := (fun u => c26 v3 v12 v16 u)
                have v19 : ¬P19 := (fun u => c28 v3 v12 v16 u)
                have v13 : ¬P13 := (fun u => c79 v10 u v15 v18)
                by_cases v9 : P9
                ·
                  have v2 : ¬P2 := (fun u => c13 u v9 v15 v19)
                  have v7 : P7 := Classical.byContradiction (fun u => c132 v2 v5 v6 u v13)
                  have v20 : ¬P20 := (fun u => c70 v7 v9 v19 u)
                  have v4 : ¬P4 := (fun u => c35 u v9 v16 v20)
                  exact c134 v2 v4 v5 v6 v13
                ·
                  have v7 : P7 := Classical.byContradiction (fun u => c129 v5 v6 u v9 v13)
                  have v20 : ¬P20 := (fun u => c72 v7 v10 v17 u)
                  have v4 : ¬P4 := (fun u => c37 u v10 v18 v20)
                  exact c130 v4 v5 v6 v9 v13
              ·
                by_cases v7 : P7
                ·
                  by_cases v17 : P17
                  ·
                    have v1 : ¬P1 := (fun u => c2 u v10 v15 v17)
                    have v20 : P20 := Classical.byContradiction (fun u => c73 v7 v10 v17 u)
                    have v19 : P19 := Classical.byContradiction (fun u => c75 v7 v12 v17 u)
                    by_cases v2 : P2
                    ·
                      have v18 : P18 := Classical.byContradiction (fun u => c14 v2 v12 u v19)
                      have v4 : ¬P4 := (fun u => c36 u v10 v18 v20)
                      have v11 : ¬P11 := (fun u => c80 u v12 v16 v18)
                      exact c163 v1 v3 v4 v5 v11
                    ·
                      have v14 : P14 := Classical.byContradiction (fun u => c111 v1 v2 v3 v6 u)
                      have v13 : P13 := Classical.byContradiction (fun u => c135 v1 v2 v3 v5 u)
                      have v18 : P18 := Classical.byContradiction (fun u => c79 v10 v13 v15 u)
                      have v4 : ¬P4 := (fun u => c36 u v10 v18 v20)
                      have v11 : ¬P11 := (fun u => c80 u v12 v16 v18)
                      exact c162 v2 v3 v4 v6 v11
                  ·
                    have v20 : ¬P20 := (fun u => c72 v7 v10 v17 u)
                    have v19 : ¬P19 := (fun u => c74 v7 v12 v17 u)
                    by_cases v2 : P2
                    ·
                      have v9 : ¬P9 := (fun u => c13 v2 u v15 v19)
                      have v18 : ¬P18 := (fun u => c15 v2 v12 u v19)
                      have v13 : ¬P13 := (fun u => c17 v2 u v15 v18)
                      have v4 : ¬P4 := (fun u => c37 u v10 v18 v20)
                      exact c130 v4 v5 v6 v9 v13
                    ·
                      by_cases v4 : P4
                      ·
                        have v9 : ¬P9 := (fun u => c35 v4 u v16 v20)
                        have v18 : P18 := Classical.byContradiction (fun u => c37 v4 v10 u v20)
                        have v11 : ¬P11 := (fun u => c39 v4 u v16 v18)
                        exact c158 v2 v3 v6 v9 v11
                      ·
                        have v13 : P13 := Classical.byContradiction (fun u => c134 v2 v4 v5 v6 u)
                        have v18 : P18 := Classical.byContradiction (fun u => c79 v10 v13 v15 u)
                        have v11 : ¬P11 := (fun u => c80 u v12 v16 v18)
                        exact c162 v2 v3 v4 v6 v11
                ·
                  by_cases v1 : P1
                  ·
                    have v17 : ¬P17 := (fun u => c2 v1 v10 v15 u)
                    by_cases v13 : P13
                    ·
                      have v18 : P18 := Classical.byContradiction (fun u => c79 v10 v13 v15 u)
                      have v11 : ¬P11 := (fun u => c80 u v12 v16 v18)
                      have v9 : P9 := Classical.byContradiction (fun u => c157 v3 v6 v7 u v11)
                      have v4 : P4 := Classical.byContradiction (fun u => c160 v3 u v6 v7 v11)
                      have v20 : P20 := Classical.byContradiction (fun u => c35 v4 v9 v16 u)
                      exact c36 v4 v10 v18 v20
                    ·
                      have v9 : P9 := Classical.byContradiction (fun u => c129 v5 v6 v7 u v13)
                      have v2 : P2 := Classical.byContradiction (fun u => c132 u v5 v6 v7 v13)
                      have v19 : P19 := Classical.byContradiction (fun u => c13 v2 v9 v15 u)
                      have v18 : P18 := Classical.byContradiction (fun u => c14 v2 v12 u v19)
                      have v11 : ¬P11 := (fun u => c80 u v12 v16 v18)
                      have v4 : P4 := Classical.byContradiction (fun u => c160 v3 u v6 v7 v11)
                      have v20 : P20 := Classical.byContradiction (fun u => c35 v4 v9 v16 u)
                      exact c36 v4 v10 v18 v20
                  ·
                    have v14 : P14 := Classical.byContradiction (fun u => c108 v1 v5 v6 v7 u)
                    have v9 : P9 := Classical.byContradiction (fun u => c174 v1 v5 v6 v7 u)
                    by_cases v2 : P2
                    ·
                      have v19 : P19 := Classical.byContradiction (fun u => c13 v2 v9 v15 u)
                      have v18 : P18 := Classical.byContradiction (fun u => c14 v2 v12 u v19)
                      have v11 : ¬P11 := (fun u => c80 u v12 v16 v18)
                      have v4 : P4 := Classical.byContradiction (fun u => c160 v3 u v6 v7 v11)
                      have v20 : P20 := Classical.byContradiction (fun u => c35 v4 v9 v16 u)
                      exact c36 v4 v10 v18 v20
                    ·
                      have v13 : P13 := Classical.byContradiction (fun u => c132 v2 v5 v6 v7 u)
                      have v18 : P18 := Classical.byContradiction (fun u => c79 v10 v13 v15 u)
                      have v11 : ¬P11 := (fun u => c80 u v12 v16 v18)
                      have v4 : P4 := Classical.byContradiction (fun u => c160 v3 u v6 v7 v11)
                      have v20 : P20 := Classical.byContradiction (fun u => c35 v4 v9 v16 u)
                      exact c36 v4 v10 v18 v20
          ·
            by_cases v4 : P4
            ·
              by_cases v13 : P13
              ·
                have v18 : P18 := Classical.byContradiction (fun u => c79 v10 v13 v15 u)
                have v20 : ¬P20 := (fun u => c36 v4 v10 v18 u)
                by_cases v3 : P3
                ·
                  have v16 : P16 := Classical.byContradiction (fun u => c20 v3 v4 u v18)
                  have v19 : P19 := Classical.byContradiction (fun u => c31 v3 v13 v18 u)
                  by_cases v17 : P17
                  ·
                    have v1 : ¬P1 := (fun u => c2 u v10 v15 v17)
                    have v7 : ¬P7 := (fun u => c73 u v10 v17 v20)
                    have v14 : P14 := Classical.byContradiction (fun u => c108 v1 v5 v6 v7 u)
                    have v9 : ¬P9 := (fun u => c76 u v14 v15 v16)
                    exact c174 v1 v5 v6 v7 v9
                  ·
                    have v8 : ¬P8 := (fun u => c22 v3 u v17 v19)
                    have v14 : ¬P14 := (fun u => c33 v3 u v16 v17)
                    have v9 : P9 := Classical.byContradiction (fun u => c92 v6 v8 u v12 v14)
                    have v7 : ¬P7 := (fun u => c71 u v9 v19 v20)
                    exact c94 v6 v7 v8 v12 v14
                ·
                  by_cases v9 : P9
                  ·
                    have v16 : P16 := Classical.byContradiction (fun u => c35 v4 v9 u v20)
                    have v14 : ¬P14 := (fun u => c76 v9 u v15 v16)
                    have v7 : P7 := Classical.byContradiction (fun u => c95 v3 v6 u v12 v14)
                    have v19 : ¬P19 := (fun u => c71 v7 v9 u v20)
                    have v2 : ¬P2 := (fun u => c13 u v9 v15 v19)
                    exact c96 v2 v3 v6 v12 v14
                  ·
                    by_cases v1 : P1
                    ·
                      have v17 : ¬P17 := (fun u => c2 v1 v10 v15 u)
                      by_cases v11 : P11
                      ·
                        have v16 : P16 := Classical.byContradiction (fun u => c39 v4 v11 u v18)
                        have v14 : ¬P14 := (fun u => c6 v1 u v15 v16)
                        have v8 : P8 := Classical.byContradiction (fun u => c92 v6 u v9 v12 v14)
                        have v7 : P7 := Classical.byContradiction (fun u => c95 v3 v6 u v12 v14)
                        have v19 : ¬P19 := (fun u => c66 v7 v8 v17 u)
                        have v2 : ¬P2 := (fun u => c19 u v13 v15 v19)
                        exact c96 v2 v3 v6 v12 v14
                      ·
                        have v8 : P8 := Classical.byContradiction (fun u => c139 v3 u v9 v11 v12)
                        have v7 : P7 := Classical.byContradiction (fun u => c157 v3 v6 u v9 v11)
                        have v19 : ¬P19 := (fun u => c66 v7 v8 v17 u)
                        have v2 : ¬P2 := (fun u => c19 u v13 v15 v19)
                        exact c158 v2 v3 v6 v9 v11
                    ·
                      have v8 : P8 := Classical.byContradiction (fun u => c143 v1 v3 u v9 v12)
                      have v7 : P7 := Classical.byContradiction (fun u => c174 v1 v5 v6 u v9)
                      have v17 : ¬P17 := (fun u => c69 v7 v8 u v20)
                      have v19 : ¬P19 := (fun u => c66 v7 v8 v17 u)
                      have v2 : ¬P2 := (fun u => c19 u v13 v15 v19)
                      exact c177 v1 v2 v3 v6 v9
              ·
                by_cases v7 : P7
                ·
                  by_cases v20 : P20
                  ·
                    have v18 : ¬P18 := (fun u => c36 v4 v10 u v20)
                    have v17 : P17 := Classical.byContradiction (fun u => c72 v7 v10 u v20)
                    have v1 : ¬P1 := (fun u => c2 u v10 v15 v17)
                    have v14 : P14 := Classical.byContradiction (fun u => c87 v1 v5 v12 v13 u)
                    have v3 : P3 := Classical.byContradiction (fun u => c121 v1 u v5 v12 v13)
                    have v16 : ¬P16 := (fun u => c21 v3 v4 u v18)
                    exact c32 v3 v14 v16 v17
                  ·
                    have v18 : P18 := Classical.byContradiction (fun u => c37 v4 v10 u v20)
                    have v17 : ¬P17 := (fun u => c73 v7 v10 u v20)
                    by_cases v9 : P9
                    ·
                      have v16 : P16 := Classical.byContradiction (fun u => c35 v4 v9 u v20)
                      have v19 : ¬P19 := (fun u => c71 v7 v9 u v20)
                      have v2 : ¬P2 := (fun u => c13 u v9 v15 v19)
                      have v14 : ¬P14 := (fun u => c76 v9 u v15 v16)
                      exact c86 v2 v6 v12 v13 v14
                    ·
                      have v14 : P14 := Classical.byContradiction (fun u => c84 v6 v9 v12 v13 u)
                      by_cases v3 : P3
                      ·
                        have v16 : P16 := Classical.byContradiction (fun u => c20 v3 v4 u v18)
                        exact c33 v3 v14 v16 v17
                      ·
                        have v11 : P11 := Classical.byContradiction (fun u => c113 v3 v9 u v12 v13)
                        have v16 : P16 := Classical.byContradiction (fun u => c39 v4 v11 u v18)
                        have v1 : ¬P1 := (fun u => c6 u v14 v15 v16)
                        exact c117 v1 v3 v9 v12 v13
                ·
                  have v8 : P8 := Classical.byContradiction (fun u => c118 v5 v7 u v12 v13)
                  have v3 : P3 := Classical.byContradiction (fun u => c119 u v5 v7 v12 v13)
                  have v9 : P9 := Classical.byContradiction (fun u => c129 v5 v6 v7 u v13)
                  have v2 : P2 := Classical.byContradiction (fun u => c132 u v5 v6 v7 v13)
                  have v19 : P19 := Classical.byContradiction (fun u => c13 v2 v9 v15 u)
                  have v17 : P17 := Classical.byContradiction (fun u => c22 v3 v8 u v19)
                  have v1 : ¬P1 := (fun u => c2 u v10 v15 v17)
                  have v14 : P14 := Classical.byContradiction (fun u => c87 v1 v5 v12 v13 u)
                  have v16 : P16 := Classical.byContradiction (fun u => c32 v3 v14 u v17)
                  exact c76 v9 v14 v15 v16
            ·
              by_cases v13 : P13
              ·
                have v18 : P18 := Classical.byContradiction (fun u => c79 v10 v13 v15 u)
                by_cases v3 : P3
                ·
                  have v19 : P19 := Classical.byContradiction (fun u => c31 v3 v13 v18 u)
                  by_cases v1 : P1
                  ·
                    have v17 : ¬P17 := (fun u => c2 v1 v10 v15 u)
                    have v8 : ¬P8 := (fun u => c22 v3 u v17 v19)
                    have v9 : P9 := Classical.byContradiction (fun u => c142 v4 v6 v8 u v12)
                    have v7 : P7 := Classical.byContradiction (fun u => c144 v4 v6 u v8 v12)
                    have v20 : P20 := Classical.byContradiction (fun u => c71 v7 v9 v19 u)
                    exact c72 v7 v10 v17 v20
                  ·
                    have v14 : P14 := Classical.byContradiction (fun u => c97 v1 v4 v5 v12 u)
                    have v9 : P9 := Classical.byContradiction (fun u => c176 v1 v4 v5 v6 u)
                    have v16 : ¬P16 := (fun u => c76 v9 v14 v15 u)
                    have v17 : ¬P17 := (fun u => c32 v3 v14 v16 u)
                    have v8 : ¬P8 := (fun u => c22 v3 u v17 v19)
                    have v7 : P7 := Classical.byContradiction (fun u => c144 v4 v6 u v8 v12)
                    have v20 : P20 := Classical.byContradiction (fun u => c71 v7 v9 v19 u)
                    exact c72 v7 v10 v17 v20
                ·
                  have v7 : P7 := Classical.byContradiction (fun u => c146 v3 v4 v6 u v12)
                  have v2 : P2 := Classical.byContradiction (fun u => c148 u v3 v4 v6 v12)
                  have v19 : P19 := Classical.byContradiction (fun u => c19 v2 v13 v15 u)
                  have v1 : P1 := Classical.byContradiction (fun u => c149 u v3 v4 v5 v12)
                  have v17 : ¬P17 := (fun u => c2 v1 v10 v15 u)
                  have v8 : ¬P8 := (fun u => c66 v7 u v17 v19)
                  have v20 : ¬P20 := (fun u => c72 v7 v10 v17 u)
                  have v9 : ¬P9 := (fun u => c71 v7 u v19 v20)
                  exact c142 v4 v6 v8 v9 v12
              ·
                have v9 : P9 := Classical.byContradiction (fun u => c116 v4 v6 u v12 v13)
                have v2 : P2 := Classical.byContradiction (fun u => c120 u v4 v6 v12 v13)
                have v19 : P19 := Classical.byContradiction (fun u => c13 v2 v9 v15 u)
                by_cases v7 : P7
                ·
                  have v20 : P20 := Classical.byContradiction (fun u => c71 v7 v9 v19 u)
                  have v17 : P17 := Classical.byContradiction (fun u => c72 v7 v10 u v20)
                  have v1 : ¬P1 := (fun u => c2 u v10 v15 v17)
                  have v14 : P14 := Classical.byContradiction (fun u => c87 v1 v5 v12 v13 u)
                  have v16 : ¬P16 := (fun u => c76 v9 v14 v15 u)
                  have v3 : ¬P3 := (fun u => c32 u v14 v16 v17)
                  exact c121 v1 v3 v5 v12 v13
                ·
                  have v8 : P8 := Classical.byContradiction (fun u => c118 v5 v7 u v12 v13)
                  have v3 : P3 := Classical.byContradiction (fun u => c119 u v5 v7 v12 v13)
                  have v17 : P17 := Classical.byContradiction (fun u => c22 v3 v8 u v19)
                  have v1 : ¬P1 := (fun u => c2 u v10 v15 v17)
                  have v14 : P14 := Classical.byContradiction (fun u => c87 v1 v5 v12 v13 u)
                  have v16 : P16 := Classical.byContradiction (fun u => c32 v3 v14 u v17)
                  exact c76 v9 v14 v15 v16
      ·
        by_cases v12 : P12
        ·
          by_cases v3 : P3
          ·
            by_cases v16 : P16
            ·
              have v17 : P17 := Classical.byContradiction (fun u => c25 v3 v12 v16 u)
              have v18 : P18 := Classical.byContradiction (fun u => c27 v3 v12 v16 u)
              have v19 : P19 := Classical.byContradiction (fun u => c29 v3 v12 v16 u)
              by_cases v14 : P14
              ·
                have v1 : ¬P1 := (fun u => c6 u v14 v15 v16)
                have v5 : ¬P5 := (fun u => c52 u v14 v15 v17)
                have v9 : ¬P9 := (fun u => c76 u v14 v15 v16)
                have v11 : P11 := Classical.byContradiction (fun u => c151 v1 v5 v9 v10 u)
                have v8 : P8 := Classical.byContradiction (fun u => c165 v1 v5 u v9 v10)
                have v7 : P7 := Classical.byContradiction (fun u => c174 v1 v5 v6 u v9)
                have v20 : P20 := Classical.byContradiction (fun u => c69 v7 v8 v17 u)
                have v4 : ¬P4 := (fun u => c40 u v11 v16 v20)
                exact c176 v1 v4 v5 v6 v9
              ·
                by_cases v9 : P9
                ·
                  by_cases v5 : P5
                  ·
                    by_cases v20 : P20
                    ·
                      have v4 : ¬P4 := (fun u => c34 u v9 v16 v20)
                      have v11 : ¬P11 := (fun u => c50 v5 u v18 v20)
                      exact c100 v4 v6 v10 v11 v14
                    ·
                      have v8 : ¬P8 := (fun u => c43 v5 u v17 v20)
                      have v7 : ¬P7 := (fun u => c71 u v9 v19 v20)
                      exact c104 v6 v7 v8 v10 v14
                  ·
                    have v7 : P7 := Classical.byContradiction (fun u => c105 v5 v6 u v10 v14)
                    have v20 : P20 := Classical.byContradiction (fun u => c71 v7 v9 v19 u)
                    have v4 : ¬P4 := (fun u => c34 u v9 v16 v20)
                    exact c106 v4 v5 v6 v10 v14
                ·
                  have v11 : P11 := Classical.byContradiction (fun u => c98 v6 v9 v10 u v14)
                  have v8 : P8 := Classical.byContradiction (fun u => c102 v6 u v9 v10 v14)
                  by_cases v5 : P5
                  ·
                    have v20 : P20 := Classical.byContradiction (fun u => c43 v5 v8 v17 u)
                    exact c50 v5 v11 v18 v20
                  ·
                    have v7 : P7 := Classical.byContradiction (fun u => c105 v5 v6 u v10 v14)
                    have v20 : P20 := Classical.byContradiction (fun u => c69 v7 v8 v17 u)
                    have v4 : ¬P4 := (fun u => c40 u v11 v16 v20)
                    exact c106 v4 v5 v6 v10 v14
            ·
              have v17 : ¬P17 := (fun u => c24 v3 v12 v16 u)
              have v18 : ¬P18 := (fun u => c26 v3 v12 v16 u)
              have v19 : ¬P19 := (fun u => c28 v3 v12 v16 u)
              by_cases v2 : P2
              ·
                have v5 : ¬P5 := (fun u => c11 v2 u v15 v18)
                have v9 : ¬P9 := (fun u => c13 v2 u v15 v19)
                have v13 : ¬P13 := (fun u => c17 v2 u v15 v18)
                have v11 : P11 := Classical.byContradiction (fun u => c122 v5 v9 v10 u v13)
                have v8 : P8 := Classical.byContradiction (fun u => c126 v5 u v9 v10 v13)
                have v7 : P7 := Classical.byContradiction (fun u => c129 v5 v6 u v9 v13)
                have v20 : ¬P20 := (fun u => c68 v7 v8 v17 u)
                have v4 : ¬P4 := (fun u => c41 u v11 v16 v20)
                exact c130 v4 v5 v6 v9 v13
              ·
                by_cases v9 : P9
                ·
                  by_cases v5 : P5
                  ·
                    by_cases v20 : P20
                    ·
                      have v8 : ¬P8 := (fun u => c42 v5 u v17 v20)
                      have v7 : ¬P7 := (fun u => c70 u v9 v19 v20)
                      exact c166 v2 v6 v7 v8 v10
                    ·
                      have v4 : ¬P4 := (fun u => c35 u v9 v16 v20)
                      have v11 : ¬P11 := (fun u => c51 v5 u v18 v20)
                      exact c154 v2 v4 v6 v10 v11
                  ·
                    have v7 : P7 := Classical.byContradiction (fun u => c168 v2 v5 v6 u v10)
                    have v20 : ¬P20 := (fun u => c70 v7 v9 v19 u)
                    have v4 : ¬P4 := (fun u => c35 u v9 v16 v20)
                    exact c170 v2 v4 v5 v6 v10
                ·
                  have v11 : P11 := Classical.byContradiction (fun u => c150 v2 v6 v9 v10 u)
                  have v8 : P8 := Classical.byContradiction (fun u => c164 v2 v6 u v9 v10)
                  by_cases v5 : P5
                  ·
                    have v20 : ¬P20 := (fun u => c42 v5 v8 v17 u)
                    exact c51 v5 v11 v18 v20
                  ·
                    have v7 : P7 := Classical.byContradiction (fun u => c168 v2 v5 v6 u v10)
                    have v20 : ¬P20 := (fun u => c68 v7 v8 v17 u)
                    have v4 : ¬P4 := (fun u => c41 u v11 v16 v20)
                    exact c170 v2 v4 v5 v6 v10
          ·
            by_cases v2 : P2
            ·
              by_cases v11 : P11
              ·
                by_cases v18 : P18
                ·
                  have v19 : P19 := Classical.byContradiction (fun u => c15 v2 v12 v18 u)
                  have v16 : P16 := Classical.byContradiction (fun u => c80 v11 v12 u v18)
                  by_cases v14 : P14
                  ·
                    have v1 : ¬P1 := (fun u => c6 u v14 v15 v16)
                    have v9 : ¬P9 := (fun u => c76 u v14 v15 v16)
                    have v7 : P7 := Classical.byContradiction (fun u => c175 v1 v3 v6 u v9)
                    have v17 : P17 := Classical.byContradiction (fun u => c74 v7 v12 u v19)
                    have v5 : ¬P5 := (fun u => c52 u v14 v15 v17)
                    have v8 : P8 := Classical.byContradiction (fun u => c165 v1 v5 u v9 v10)
                    have v20 : P20 := Classical.byContradiction (fun u => c69 v7 v8 v17 u)
                    have v4 : ¬P4 := (fun u => c40 u v11 v16 v20)
                    exact c176 v1 v4 v5 v6 v9
                  ·
                    by_cases v7 : P7
                    ·
                      have v17 : P17 := Classical.byContradiction (fun u => c74 v7 v12 u v19)
                      by_cases v20 : P20
                      ·
                        have v4 : ¬P4 := (fun u => c40 u v11 v16 v20)
                        have v5 : ¬P5 := (fun u => c50 u v11 v18 v20)
                        exact c106 v4 v5 v6 v10 v14
                      ·
                        have v8 : ¬P8 := (fun u => c69 v7 u v17 v20)
                        have v9 : ¬P9 := (fun u => c71 v7 u v19 v20)
                        exact c102 v6 v8 v9 v10 v14
                    ·
                      have v8 : P8 := Classical.byContradiction (fun u => c104 v6 v7 u v10 v14)
                      have v5 : P5 := Classical.byContradiction (fun u => c105 u v6 v7 v10 v14)
                      have v20 : ¬P20 := (fun u => c50 v5 v11 v18 u)
                      have v17 : ¬P17 := (fun u => c43 v5 v8 u v20)
                      have v1 : ¬P1 := (fun u => c5 u v12 v16 v17)
                      exact c109 v1 v3 v6 v7 v14
                ·
                  have v5 : ¬P5 := (fun u => c11 v2 u v15 v18)
                  have v19 : ¬P19 := (fun u => c14 v2 v12 v18 u)
                  have v9 : ¬P9 := (fun u => c13 v2 u v15 v19)
                  have v13 : ¬P13 := (fun u => c17 v2 u v15 v18)
                  have v16 : ¬P16 := (fun u => c81 v11 v12 u v18)
                  have v8 : P8 := Classical.byContradiction (fun u => c126 v5 u v9 v10 v13)
                  have v7 : P7 := Classical.byContradiction (fun u => c129 v5 v6 u v9 v13)
                  have v17 : ¬P17 := (fun u => c67 v7 v8 u v19)
                  have v20 : ¬P20 := (fun u => c68 v7 v8 v17 u)
                  have v4 : ¬P4 := (fun u => c41 u v11 v16 v20)
                  exact c130 v4 v5 v6 v9 v13
              ·
                by_cases v7 : P7
                ·
                  by_cases v19 : P19
                  ·
                    have v18 : P18 := Classical.byContradiction (fun u => c14 v2 v12 u v19)
                    have v17 : P17 := Classical.byContradiction (fun u => c74 v7 v12 u v19)
                    by_cases v14 : P14
                    ·
                      have v1 : ¬P1 := (fun u => c8 u v14 v15 v17)
                      have v5 : ¬P5 := (fun u => c52 u v14 v15 v17)
                      exact c155 v1 v3 v5 v10 v11
                    ·
                      have v9 : P9 := Classical.byContradiction (fun u => c98 v6 u v10 v11 v14)
                      have v20 : P20 := Classical.byContradiction (fun u => c71 v7 v9 v19 u)
                      have v4 : P4 := Classical.byContradiction (fun u => c100 u v6 v10 v11 v14)
                      have v16 : ¬P16 := (fun u => c34 v4 v9 u v20)
                      have v1 : ¬P1 := (fun u => c4 u v12 v16 v17)
                      exact c101 v1 v3 v10 v11 v14
                  ·
                    have v9 : ¬P9 := (fun u => c13 v2 u v15 v19)
                    have v18 : ¬P18 := (fun u => c15 v2 v12 u v19)
                    have v5 : ¬P5 := (fun u => c11 v2 u v15 v18)
                    have v13 : ¬P13 := (fun u => c17 v2 u v15 v18)
                    exact c122 v5 v9 v10 v11 v13
                ·
                  have v8 : P8 := Classical.byContradiction (fun u => c152 v3 v7 u v10 v11)
                  have v5 : P5 := Classical.byContradiction (fun u => c153 v3 u v7 v10 v11)
                  have v18 : P18 := Classical.byContradiction (fun u => c11 v2 v5 v15 u)
                  have v19 : P19 := Classical.byContradiction (fun u => c15 v2 v12 v18 u)
                  have v9 : P9 := Classical.byContradiction (fun u => c157 v3 v6 v7 u v11)
                  have v4 : P4 := Classical.byContradiction (fun u => c160 v3 u v6 v7 v11)
                  by_cases v14 : P14
                  ·
                    have v17 : ¬P17 := (fun u => c52 v5 v14 v15 u)
                    have v20 : ¬P20 := (fun u => c42 v5 v8 v17 u)
                    have v16 : P16 := Classical.byContradiction (fun u => c35 v4 v9 u v20)
                    exact c76 v9 v14 v15 v16
                  ·
                    have v1 : P1 := Classical.byContradiction (fun u => c101 u v3 v10 v11 v14)
                    by_cases v16 : P16
                    ·
                      have v17 : P17 := Classical.byContradiction (fun u => c5 v1 v12 v16 u)
                      have v20 : ¬P20 := (fun u => c34 v4 v9 v16 u)
                      exact c43 v5 v8 v17 v20
                    ·
                      have v17 : ¬P17 := (fun u => c4 v1 v12 v16 u)
                      have v20 : P20 := Classical.byContradiction (fun u => c35 v4 v9 v16 u)
                      exact c42 v5 v8 v17 v20
            ·
              by_cases v11 : P11
              ·
                by_cases v5 : P5
                ·
                  by_cases v1 : P1
                  ·
                    by_cases v16 : P16
                    ·
                      have v17 : P17 := Classical.byContradiction (fun u => c5 v1 v12 v16 u)
                      have v14 : ¬P14 := (fun u => c6 v1 u v15 v16)
                      have v18 : P18 := Classical.byContradiction (fun u => c81 v11 v12 v16 u)
                      have v20 : ¬P20 := (fun u => c50 v5 v11 v18 u)
                      have v8 : ¬P8 := (fun u => c43 v5 u v17 v20)
                      have v9 : P9 := Classical.byContradiction (fun u => c102 v6 v8 u v10 v14)
                      have v7 : P7 := Classical.byContradiction (fun u => c104 v6 u v8 v10 v14)
                      have v19 : ¬P19 := (fun u => c71 v7 v9 u v20)
                      exact c75 v7 v12 v17 v19
                    ·
                      have v17 : ¬P17 := (fun u => c4 v1 v12 v16 u)
                      have v18 : ¬P18 := (fun u => c80 v11 v12 v16 u)
                      have v20 : P20 := Classical.byContradiction (fun u => c51 v5 v11 v18 u)
                      have v8 : ¬P8 := (fun u => c42 v5 u v17 v20)
                      have v9 : P9 := Classical.byContradiction (fun u => c164 v2 v6 v8 u v10)
                      have v7 : P7 := Classical.byContradiction (fun u => c166 v2 v6 u v8 v10)
                      have v19 : P19 := Classical.byContradiction (fun u => c70 v7 v9 u v20)
                      exact c74 v7 v12 v17 v19
                  ·
                    have v14 : P14 := Classical.byContradiction (fun u => c107 v1 v2 v3 v10 u)
                    have v17 : ¬P17 := (fun u => c52 v5 v14 v15 u)
                    have v9 : P9 := Classical.byContradiction (fun u => c177 v1 v2 v3 v6 u)
                    have v16 : ¬P16 := (fun u => c76 v9 v14 v15 u)
                    have v18 : ¬P18 := (fun u => c80 v11 v12 v16 u)
                    have v20 : P20 := Classical.byContradiction (fun u => c51 v5 v11 v18 u)
                    have v8 : ¬P8 := (fun u => c42 v5 u v17 v20)
                    have v7 : P7 := Classical.byContradiction (fun u => c166 v2 v6 u v8 v10)
                    have v19 : P19 := Classical.byContradiction (fun u => c70 v7 v9 u v20)
                    exact c74 v7 v12 v17 v19
                ·
                  have v7 : P7 := Classical.byContradiction (fun u => c168 v2 v5 v6 u v10)
                  have v4 : P4 := Classical.byContradiction (fun u => c170 v2 u v5 v6 v10)
                  have v1 : P1 := Classical.byContradiction (fun u => c171 u v2 v3 v5 v10)
                  by_cases v16 : P16
                  ·
                    have v17 : P17 := Classical.byContradiction (fun u => c5 v1 v12 v16 u)
                    have v14 : ¬P14 := (fun u => c6 v1 u v15 v16)
                    have v18 : P18 := Classical.byContradiction (fun u => c38 v4 v11 v16 u)
                    have v20 : ¬P20 := (fun u => c40 v4 v11 v16 u)
                    have v8 : ¬P8 := (fun u => c69 v7 u v17 v20)
                    have v19 : P19 := Classical.byContradiction (fun u => c75 v7 v12 v17 u)
                    have v9 : ¬P9 := (fun u => c71 v7 u v19 v20)
                    exact c102 v6 v8 v9 v10 v14
                  ·
                    have v17 : ¬P17 := (fun u => c4 v1 v12 v16 u)
                    have v18 : ¬P18 := (fun u => c39 v4 v11 v16 u)
                    have v20 : P20 := Classical.byContradiction (fun u => c41 v4 v11 v16 u)
                    have v8 : ¬P8 := (fun u => c68 v7 u v17 v20)
                    have v19 : ¬P19 := (fun u => c74 v7 v12 v17 u)
                    have v9 : ¬P9 := (fun u => c70 v7 u v19 v20)
                    exact c164 v2 v6 v8 v9 v10
              ·
                have v9 : P9 := Classical.byContradiction (fun u => c150 v2 v6 u v10 v11)
                have v4 : P4 := Classical.byContradiction (fun u => c154 v2 u v6 v10 v11)
                by_cases v7 : P7
                ·
                  by_cases v1 : P1
                  ·
                    by_cases v17 : P17
                    ·
                      have v16 : P16 := Classical.byContradiction (fun u => c4 v1 v12 u v17)
                      have v14 : ¬P14 := (fun u => c6 v1 u v15 v16)
                      have v20 : ¬P20 := (fun u => c34 v4 v9 v16 u)
                      have v8 : ¬P8 := (fun u => c69 v7 u v17 v20)
                      have v19 : ¬P19 := (fun u => c71 v7 v9 u v20)
                      exact c75 v7 v12 v17 v19
                    ·
                      have v16 : ¬P16 := (fun u => c5 v1 v12 u v17)
                      have v20 : P20 := Classical.byContradiction (fun u => c35 v4 v9 v16 u)
                      have v8 : ¬P8 := (fun u => c68 v7 u v17 v20)
                      have v19 : P19 := Classical.byContradiction (fun u => c70 v7 v9 u v20)
                      exact c74 v7 v12 v17 v19
                  ·
                    have v14 : P14 := Classical.byContradiction (fun u => c101 v1 v3 v10 v11 u)
                    have v16 : ¬P16 := (fun u => c76 v9 v14 v15 u)
                    have v20 : P20 := Classical.byContradiction (fun u => c35 v4 v9 v16 u)
                    have v19 : P19 := Classical.byContradiction (fun u => c70 v7 v9 u v20)
                    have v17 : P17 := Classical.byContradiction (fun u => c74 v7 v12 u v19)
                    have v5 : ¬P5 := (fun u => c52 u v14 v15 v17)
                    exact c155 v1 v3 v5 v10 v11
                ·
                  have v8 : P8 := Classical.byContradiction (fun u => c152 v3 v7 u v10 v11)
                  have v5 : P5 := Classical.byContradiction (fun u => c153 v3 u v7 v10 v11)
                  by_cases v14 : P14
                  ·
                    have v17 : ¬P17 := (fun u => c52 v5 v14 v15 u)
                    have v20 : ¬P20 := (fun u => c42 v5 v8 v17 u)
                    have v16 : P16 := Classical.byContradiction (fun u => c35 v4 v9 u v20)
                    exact c76 v9 v14 v15 v16
                  ·
                    have v1 : P1 := Classical.byContradiction (fun u => c101 u v3 v10 v11 v14)
                    by_cases v16 : P16
                    ·
                      have v17 : P17 := Classical.byContradiction (fun u => c5 v1 v12 v16 u)
                      have v20 : ¬P20 := (fun u => c34 v4 v9 v16 u)
                      exact c43 v5 v8 v17 v20
                    ·
                      have v17 : ¬P17 := (fun u => c4 v1 v12 v16 u)
                      have v20 : P20 := Classical.byContradiction (fun u => c35 v4 v9 v16 u)
                      exact c42 v5 v8 v17 v20
        ·
          by_cases v14 : P14
          ·
            by_cases v5 : P5
            ·
              have v17 : ¬P17 := (fun u => c52 v5 v14 v15 u)
              by_cases v2 : P2
              ·
                have v18 : P18 := Classical.byContradiction (fun u => c11 v2 v5 v15 u)
                by_cases v9 : P9
                ·
                  have v19 : P19 := Classical.byContradiction (fun u => c13 v2 v9 v15 u)
                  have v16 : ¬P16 := (fun u => c76 v9 v14 v15 u)
                  by_cases v4 : P4
                  ·
                    have v3 : ¬P3 := (fun u => c20 u v4 v16 v18)
                    have v20 : P20 := Classical.byContradiction (fun u => c35 v4 v9 v16 u)
                    have v11 : ¬P11 := (fun u => c39 v4 u v16 v18)
                    have v8 : ¬P8 := (fun u => c42 v5 u v17 v20)
                    exact c137 v3 v8 v10 v11 v12
                  ·
                    by_cases v8 : P8
                    ·
                      have v3 : ¬P3 := (fun u => c22 u v8 v17 v19)
                      have v20 : ¬P20 := (fun u => c42 v5 v8 v17 u)
                      have v7 : ¬P7 := (fun u => c66 u v8 v17 v19)
                      exact c146 v3 v4 v6 v7 v12
                    ·
                      have v11 : P11 := Classical.byContradiction (fun u => c136 v4 v8 v10 u v12)
                      have v20 : ¬P20 := (fun u => c50 v5 v11 v18 u)
                      have v7 : ¬P7 := (fun u => c71 u v9 v19 v20)
                      exact c144 v4 v6 v7 v8 v12
                ·
                  by_cases v3 : P3
                  ·
                    have v16 : ¬P16 := (fun u => c33 v3 v14 u v17)
                    have v4 : ¬P4 := (fun u => c20 v3 u v16 v18)
                    have v13 : P13 := Classical.byContradiction (fun u => c116 v4 v6 v9 v12 u)
                    have v19 : P19 := Classical.byContradiction (fun u => c19 v2 v13 v15 u)
                    have v8 : ¬P8 := (fun u => c22 v3 u v17 v19)
                    exact c142 v4 v6 v8 v9 v12
                  ·
                    by_cases v11 : P11
                    ·
                      have v20 : ¬P20 := (fun u => c50 v5 v11 v18 u)
                      by_cases v4 : P4
                      ·
                        have v16 : P16 := Classical.byContradiction (fun u => c39 v4 v11 u v18)
                        have v1 : ¬P1 := (fun u => c6 u v14 v15 v16)
                        have v13 : P13 := Classical.byContradiction (fun u => c117 v1 v3 v9 v12 u)
                        have v19 : P19 := Classical.byContradiction (fun u => c19 v2 v13 v15 u)
                        have v8 : P8 := Classical.byContradiction (fun u => c143 v1 v3 u v9 v12)
                        have v7 : ¬P7 := (fun u => c66 u v8 v17 v19)
                        exact c175 v1 v3 v6 v7 v9
                      ·
                        have v13 : P13 := Classical.byContradiction (fun u => c116 v4 v6 v9 v12 u)
                        have v19 : P19 := Classical.byContradiction (fun u => c19 v2 v13 v15 u)
                        have v8 : P8 := Classical.byContradiction (fun u => c142 v4 v6 u v9 v12)
                        have v7 : ¬P7 := (fun u => c66 u v8 v17 v19)
                        exact c146 v3 v4 v6 v7 v12
                    ·
                      have v13 : P13 := Classical.byContradiction (fun u => c113 v3 v9 v11 v12 u)
                      have v19 : P19 := Classical.byContradiction (fun u => c19 v2 v13 v15 u)
                      have v8 : P8 := Classical.byContradiction (fun u => c137 v3 u v10 v11 v12)
                      have v20 : ¬P20 := (fun u => c42 v5 v8 v17 u)
                      have v7 : ¬P7 := (fun u => c66 u v8 v17 v19)
                      exact c157 v3 v6 v7 v9 v11
              ·
                by_cases v8 : P8
                ·
                  have v20 : ¬P20 := (fun u => c42 v5 v8 v17 u)
                  by_cases v3 : P3
                  ·
                    have v19 : ¬P19 := (fun u => c22 v3 v8 v17 u)
                    have v16 : ¬P16 := (fun u => c33 v3 v14 u v17)
                    by_cases v4 : P4
                    ·
                      have v18 : ¬P18 := (fun u => c20 v3 v4 v16 u)
                      have v9 : ¬P9 := (fun u => c35 v4 u v16 v20)
                      have v11 : ¬P11 := (fun u => c41 v4 u v16 v20)
                      exact c150 v2 v6 v9 v10 v11
                    ·
                      have v13 : P13 := Classical.byContradiction (fun u => c120 v2 v4 v6 v12 u)
                      have v18 : ¬P18 := (fun u => c31 v3 v13 u v19)
                      have v11 : ¬P11 := (fun u => c51 v5 u v18 v20)
                      exact c154 v2 v4 v6 v10 v11
                  ·
                    have v4 : P4 := Classical.byContradiction (fun u => c148 v2 v3 u v6 v12)
                    by_cases v9 : P9
                    ·
                      have v16 : P16 := Classical.byContradiction (fun u => c35 v4 v9 u v20)
                      exact c76 v9 v14 v15 v16
                    ·
                      have v11 : P11 := Classical.byContradiction (fun u => c150 v2 v6 v9 v10 u)
                      have v16 : P16 := Classical.byContradiction (fun u => c41 v4 v11 u v20)
                      have v1 : ¬P1 := (fun u => c6 u v14 v15 v16)
                      exact c177 v1 v2 v3 v6 v9
                ·
                  have v13 : P13 := Classical.byContradiction (fun u => c115 v2 v8 v10 v12 u)
                  have v3 : P3 := Classical.byContradiction (fun u => c141 v2 u v8 v10 v12)
                  have v16 : ¬P16 := (fun u => c33 v3 v14 u v17)
                  have v9 : P9 := Classical.byContradiction (fun u => c164 v2 v6 v8 u v10)
                  have v7 : P7 := Classical.byContradiction (fun u => c166 v2 v6 u v8 v10)
                  by_cases v4 : P4
                  ·
                    have v18 : ¬P18 := (fun u => c20 v3 v4 v16 u)
                    have v19 : ¬P19 := (fun u => c30 v3 v13 v18 u)
                    have v20 : P20 := Classical.byContradiction (fun u => c35 v4 v9 v16 u)
                    exact c70 v7 v9 v19 v20
                  ·
                    have v11 : P11 := Classical.byContradiction (fun u => c136 v4 v8 v10 u v12)
                    by_cases v18 : P18
                    ·
                      have v19 : P19 := Classical.byContradiction (fun u => c31 v3 v13 v18 u)
                      have v20 : ¬P20 := (fun u => c50 v5 v11 v18 u)
                      exact c71 v7 v9 v19 v20
                    ·
                      have v19 : ¬P19 := (fun u => c30 v3 v13 v18 u)
                      have v20 : P20 := Classical.byContradiction (fun u => c51 v5 v11 v18 u)
                      exact c70 v7 v9 v19 v20
            ·
              by_cases v9 : P9
              ·
                have v16 : ¬P16 := (fun u => c76 v9 v14 v15 u)
                by_cases v3 : P3
                ·
                  have v17 : ¬P17 := (fun u => c32 v3 v14 v16 u)
                  by_cases v4 : P4
                  ·
                    have v18 : ¬P18 := (fun u => c20 v3 v4 v16 u)
                    have v20 : P20 := Classical.byContradiction (fun u => c35 v4 v9 v16 u)
                    by_cases v2 : P2
                    ·
                      have v19 : P19 := Classical.byContradiction (fun u => c13 v2 v9 v15 u)
                      have v13 : ¬P13 := (fun u => c17 v2 u v15 v18)
                      have v8 : ¬P8 := (fun u => c22 v3 u v17 v19)
                      exact c114 v5 v8 v10 v12 v13
                    ·
                      have v7 : P7 := Classical.byContradiction (fun u => c168 v2 v5 v6 u v10)
                      have v8 : ¬P8 := (fun u => c68 v7 u v17 v20)
                      have v19 : P19 := Classical.byContradiction (fun u => c70 v7 v9 u v20)
                      have v13 : ¬P13 := (fun u => c30 v3 u v18 v19)
                      exact c114 v5 v8 v10 v12 v13
                  ·
                    have v8 : P8 := Classical.byContradiction (fun u => c140 v4 v5 u v10 v12)
                    have v19 : ¬P19 := (fun u => c22 v3 v8 v17 u)
                    have v2 : ¬P2 := (fun u => c13 u v9 v15 v19)
                    exact c170 v2 v4 v5 v6 v10
                ·
                  by_cases v2 : P2
                  ·
                    have v19 : P19 := Classical.byContradiction (fun u => c13 v2 v9 v15 u)
                    by_cases v4 : P4
                    ·
                      have v20 : P20 := Classical.byContradiction (fun u => c35 v4 v9 v16 u)
                      by_cases v13 : P13
                      ·
                        have v18 : P18 := Classical.byContradiction (fun u => c17 v2 v13 v15 u)
                        have v11 : ¬P11 := (fun u => c39 v4 u v16 v18)
                        have v8 : P8 := Classical.byContradiction (fun u => c137 v3 u v10 v11 v12)
                        have v7 : P7 := Classical.byContradiction (fun u => c153 v3 v5 u v10 v11)
                        have v17 : P17 := Classical.byContradiction (fun u => c66 v7 v8 u v19)
                        have v1 : ¬P1 := (fun u => c8 u v14 v15 v17)
                        exact c155 v1 v3 v5 v10 v11
                      ·
                        have v8 : P8 := Classical.byContradiction (fun u => c114 v5 u v10 v12 v13)
                        have v7 : P7 := Classical.byContradiction (fun u => c119 v3 v5 u v12 v13)
                        have v17 : P17 := Classical.byContradiction (fun u => c66 v7 v8 u v19)
                        have v1 : ¬P1 := (fun u => c8 u v14 v15 v17)
                        exact c121 v1 v3 v5 v12 v13
                    ·
                      have v8 : P8 := Classical.byContradiction (fun u => c140 v4 v5 u v10 v12)
                      have v7 : P7 := Classical.byContradiction (fun u => c146 v3 v4 v6 u v12)
                      have v17 : P17 := Classical.byContradiction (fun u => c66 v7 v8 u v19)
                      have v1 : ¬P1 := (fun u => c8 u v14 v15 v17)
                      exact c149 v1 v3 v4 v5 v12
                  ·
                    have v8 : P8 := Classical.byContradiction (fun u => c141 v2 v3 u v10 v12)
                    have v4 : P4 := Classical.byContradiction (fun u => c148 v2 v3 u v6 v12)
                    have v20 : P20 := Classical.byContradiction (fun u => c35 v4 v9 v16 u)
                    have v7 : P7 := Classical.byContradiction (fun u => c168 v2 v5 v6 u v10)
                    have v17 : P17 := Classical.byContradiction (fun u => c68 v7 v8 u v20)
                    have v1 : ¬P1 := (fun u => c8 u v14 v15 v17)
                    exact c171 v1 v2 v3 v5 v10
              ·
                by_cases v13 : P13
                ·
                  by_cases v3 : P3
                  ·
                    by_cases v4 : P4
                    ·
                      by_cases v16 : P16
                      ·
                        have v1 : ¬P1 := (fun u => c6 u v14 v15 v16)
                        have v18 : P18 := Classical.byContradiction (fun u => c21 v3 v4 v16 u)
                        have v19 : P19 := Classical.byContradiction (fun u => c31 v3 v13 v18 u)
                        have v17 : P17 := Classical.byContradiction (fun u => c33 v3 v14 v16 u)
                        have v11 : P11 := Classical.byContradiction (fun u => c151 v1 v5 v9 v10 u)
                        have v20 : ¬P20 := (fun u => c40 v4 v11 v16 u)
                        have v8 : P8 := Classical.byContradiction (fun u => c165 v1 v5 u v9 v10)
                        have v7 : ¬P7 := (fun u => c69 u v8 v17 v20)
                        exact c174 v1 v5 v6 v7 v9
                      ·
                        have v18 : ¬P18 := (fun u => c20 v3 v4 v16 u)
                        have v2 : ¬P2 := (fun u => c17 u v13 v15 v18)
                        have v19 : ¬P19 := (fun u => c30 v3 v13 v18 u)
                        have v17 : ¬P17 := (fun u => c32 v3 v14 v16 u)
                        have v11 : P11 := Classical.byContradiction (fun u => c150 v2 v6 v9 v10 u)
                        have v20 : P20 := Classical.byContradiction (fun u => c41 v4 v11 v16 u)
                        have v8 : P8 := Classical.byContradiction (fun u => c164 v2 v6 u v9 v10)
                        have v7 : ¬P7 := (fun u => c68 u v8 v17 v20)
                        exact c168 v2 v5 v6 v7 v10
                    ·
                      have v8 : P8 := Classical.byContradiction (fun u => c140 v4 v5 u v10 v12)
                      have v2 : P2 := Classical.byContradiction (fun u => c170 u v4 v5 v6 v10)
                      have v18 : P18 := Classical.byContradiction (fun u => c17 v2 v13 v15 u)
                      have v19 : P19 := Classical.byContradiction (fun u => c19 v2 v13 v15 u)
                      have v17 : P17 := Classical.byContradiction (fun u => c22 v3 v8 u v19)
                      have v1 : ¬P1 := (fun u => c8 u v14 v15 v17)
                      exact c176 v1 v4 v5 v6 v9
                  ·
                    by_cases v1 : P1
                    ·
                      have v16 : ¬P16 := (fun u => c6 v1 v14 v15 u)
                      have v17 : ¬P17 := (fun u => c8 v1 v14 v15 u)
                      by_cases v2 : P2
                      ·
                        have v18 : P18 := Classical.byContradiction (fun u => c17 v2 v13 v15 u)
                        have v19 : P19 := Classical.byContradiction (fun u => c19 v2 v13 v15 u)
                        by_cases v4 : P4
                        ·
                          have v11 : ¬P11 := (fun u => c39 v4 u v16 v18)
                          have v8 : P8 := Classical.byContradiction (fun u => c137 v3 u v10 v11 v12)
                          have v7 : ¬P7 := (fun u => c66 u v8 v17 v19)
                          exact c153 v3 v5 v7 v10 v11
                        ·
                          have v8 : P8 := Classical.byContradiction (fun u => c140 v4 v5 u v10 v12)
                          have v7 : ¬P7 := (fun u => c66 u v8 v17 v19)
                          exact c146 v3 v4 v6 v7 v12
                      ·
                        have v8 : P8 := Classical.byContradiction (fun u => c141 v2 v3 u v10 v12)
                        have v4 : P4 := Classical.byContradiction (fun u => c148 v2 v3 u v6 v12)
                        have v11 : P11 := Classical.byContradiction (fun u => c150 v2 v6 v9 v10 u)
                        have v18 : ¬P18 := (fun u => c39 v4 v11 v16 u)
                        have v20 : P20 := Classical.byContradiction (fun u => c41 v4 v11 v16 u)
                        have v7 : ¬P7 := (fun u => c68 u v8 v17 v20)
                        exact c168 v2 v5 v6 v7 v10
                    ·
                      have v8 : P8 := Classical.byContradiction (fun u => c143 v1 v3 u v9 v12)
                      have v4 : P4 := Classical.byContradiction (fun u => c149 v1 v3 u v5 v12)
                      have v11 : P11 := Classical.byContradiction (fun u => c151 v1 v5 v9 v10 u)
                      have v2 : P2 := Classical.byContradiction (fun u => c171 v1 u v3 v5 v10)
                      have v18 : P18 := Classical.byContradiction (fun u => c17 v2 v13 v15 u)
                      have v19 : P19 := Classical.byContradiction (fun u => c19 v2 v13 v15 u)
                      have v16 : P16 := Classical.byContradiction (fun u => c39 v4 v11 u v18)
                      have v20 : ¬P20 := (fun u => c40 v4 v11 v16 u)
                      have v7 : P7 := Classical.byContradiction (fun u => c174 v1 v5 v6 u v9)
                      have v17 : P17 := Classical.byContradiction (fun u => c66 v7 v8 u v19)
                      exact c69 v7 v8 v17 v20
                ·
                  have v8 : P8 := Classical.byContradiction (fun u => c114 v5 u v10 v12 v13)
                  have v4 : P4 := Classical.byContradiction (fun u => c116 u v6 v9 v12 v13)
                  have v11 : P11 := Classical.byContradiction (fun u => c122 v5 v9 v10 u v13)
                  have v7 : P7 := Classical.byContradiction (fun u => c129 v5 v6 u v9 v13)
                  by_cases v16 : P16
                  ·
                    have v1 : ¬P1 := (fun u => c6 u v14 v15 v16)
                    have v18 : P18 := Classical.byContradiction (fun u => c38 v4 v11 v16 u)
                    have v20 : ¬P20 := (fun u => c40 v4 v11 v16 u)
                    have v17 : ¬P17 := (fun u => c69 v7 v8 u v20)
                    have v3 : ¬P3 := (fun u => c33 u v14 v16 v17)
                    exact c117 v1 v3 v9 v12 v13
                  ·
                    have v18 : ¬P18 := (fun u => c39 v4 v11 v16 u)
                    have v20 : P20 := Classical.byContradiction (fun u => c41 v4 v11 v16 u)
                    have v17 : P17 := Classical.byContradiction (fun u => c68 v7 v8 u v20)
                    have v1 : ¬P1 := (fun u => c8 u v14 v15 v17)
                    have v3 : ¬P3 := (fun u => c32 u v14 v16 v17)
                    exact c117 v1 v3 v9 v12 v13
          ·
            by_cases v5 : P5
            ·
              by_cases v2 : P2
              ·
                have v18 : P18 := Classical.byContradiction (fun u => c11 v2 v5 v15 u)
                by_cases v9 : P9
                ·
                  have v19 : P19 := Classical.byContradiction (fun u => c13 v2 v9 v15 u)
                  by_cases v11 : P11
                  ·
                    have v20 : ¬P20 := (fun u => c50 v5 v11 v18 u)
                    have v7 : ¬P7 := (fun u => c71 u v9 v19 v20)
                    have v8 : P8 := Classical.byContradiction (fun u => c94 v6 v7 u v12 v14)
                    have v17 : ¬P17 := (fun u => c43 v5 v8 u v20)
                    have v3 : ¬P3 := (fun u => c22 u v8 v17 v19)
                    exact c95 v3 v6 v7 v12 v14
                  ·
                    have v4 : P4 := Classical.byContradiction (fun u => c88 u v10 v11 v12 v14)
                    have v3 : P3 := Classical.byContradiction (fun u => c89 u v10 v11 v12 v14)
                    have v16 : P16 := Classical.byContradiction (fun u => c20 v3 v4 u v18)
                    have v20 : ¬P20 := (fun u => c34 v4 v9 v16 u)
                    have v7 : ¬P7 := (fun u => c71 u v9 v19 v20)
                    have v8 : P8 := Classical.byContradiction (fun u => c94 v6 v7 u v12 v14)
                    have v17 : P17 := Classical.byContradiction (fun u => c22 v3 v8 u v19)
                    exact c43 v5 v8 v17 v20
                ·
                  have v13 : P13 := Classical.byContradiction (fun u => c84 v6 v9 v12 u v14)
                  have v19 : P19 := Classical.byContradiction (fun u => c19 v2 v13 v15 u)
                  have v8 : P8 := Classical.byContradiction (fun u => c92 v6 u v9 v12 v14)
                  have v11 : P11 := Classical.byContradiction (fun u => c98 v6 v9 v10 u v14)
                  have v20 : ¬P20 := (fun u => c50 v5 v11 v18 u)
                  have v17 : ¬P17 := (fun u => c43 v5 v8 u v20)
                  have v3 : ¬P3 := (fun u => c22 u v8 v17 v19)
                  have v7 : ¬P7 := (fun u => c66 u v8 v17 v19)
                  exact c95 v3 v6 v7 v12 v14
              ·
                have v13 : P13 := Classical.byContradiction (fun u => c83 v2 v10 v12 u v14)
                have v3 : P3 := Classical.byContradiction (fun u => c91 v2 u v10 v12 v14)
                by_cases v8 : P8
                ·
                  by_cases v11 : P11
                  ·
                    by_cases v20 : P20
                    ·
                      have v17 : P17 := Classical.byContradiction (fun u => c42 v5 v8 u v20)
                      have v19 : P19 := Classical.byContradiction (fun u => c23 v3 v8 v17 u)
                      have v18 : P18 := Classical.byContradiction (fun u => c30 v3 v13 u v19)
                      exact c50 v5 v11 v18 v20
                    ·
                      have v17 : ¬P17 := (fun u => c43 v5 v8 u v20)
                      have v19 : ¬P19 := (fun u => c22 v3 v8 v17 u)
                      have v18 : ¬P18 := (fun u => c31 v3 v13 u v19)
                      exact c51 v5 v11 v18 v20
                  ·
                    have v4 : P4 := Classical.byContradiction (fun u => c88 u v10 v11 v12 v14)
                    have v9 : P9 := Classical.byContradiction (fun u => c98 v6 u v10 v11 v14)
                    by_cases v17 : P17
                    ·
                      have v19 : P19 := Classical.byContradiction (fun u => c23 v3 v8 v17 u)
                      have v18 : P18 := Classical.byContradiction (fun u => c30 v3 v13 u v19)
                      have v16 : P16 := Classical.byContradiction (fun u => c20 v3 v4 u v18)
                      have v20 : ¬P20 := (fun u => c34 v4 v9 v16 u)
                      exact c43 v5 v8 v17 v20
                    ·
                      have v19 : ¬P19 := (fun u => c22 v3 v8 v17 u)
                      have v18 : ¬P18 := (fun u => c31 v3 v13 u v19)
                      have v16 : ¬P16 := (fun u => c21 v3 v4 u v18)
                      have v20 : P20 := Classical.byContradiction (fun u => c35 v4 v9 v16 u)
                      exact c42 v5 v8 v17 v20
                ·
                  have v9 : P9 := Classical.byContradiction (fun u => c92 v6 v8 u v12 v14)
                  have v7 : P7 := Classical.byContradiction (fun u => c94 v6 u v8 v12 v14)
                  by_cases v4 : P4
                  ·
                    by_cases v16 : P16
                    ·
                      have v18 : P18 := Classical.byContradiction (fun u => c21 v3 v4 v16 u)
                      have v19 : P19 := Classical.byContradiction (fun u => c31 v3 v13 v18 u)
                      have v20 : ¬P20 := (fun u => c34 v4 v9 v16 u)
                      exact c71 v7 v9 v19 v20
                    ·
                      have v18 : ¬P18 := (fun u => c20 v3 v4 v16 u)
                      have v19 : ¬P19 := (fun u => c30 v3 v13 v18 u)
                      have v20 : P20 := Classical.byContradiction (fun u => c35 v4 v9 v16 u)
                      exact c70 v7 v9 v19 v20
                  ·
                    have v11 : P11 := Classical.byContradiction (fun u => c88 v4 v10 u v12 v14)
                    by_cases v18 : P18
                    ·
                      have v19 : P19 := Classical.byContradiction (fun u => c31 v3 v13 v18 u)
                      have v20 : ¬P20 := (fun u => c50 v5 v11 v18 u)
                      exact c71 v7 v9 v19 v20
                    ·
                      have v19 : ¬P19 := (fun u => c30 v3 v13 v18 u)
                      have v20 : P20 := Classical.byContradiction (fun u => c51 v5 v11 v18 u)
                      exact c70 v7 v9 v19 v20
            ·
              have v13 : P13 := Classical.byContradiction (fun u => c82 v5 v10 v12 u v14)
              have v4 : P4 := Classical.byContradiction (fun u => c90 u v5 v10 v12 v14)
              have v7 : P7 := Classical.byContradiction (fun u => c105 v5 v6 u v10 v14)
              by_cases v9 : P9
              ·
                by_cases v3 : P3
                ·
                  by_cases v19 : P19
                  ·
                    have v18 : P18 := Classical.byContradiction (fun u => c30 v3 v13 u v19)
                    have v16 : P16 := Classical.byContradiction (fun u => c20 v3 v4 u v18)
                    have v20 : ¬P20 := (fun u => c34 v4 v9 v16 u)
                    exact c71 v7 v9 v19 v20
                  ·
                    have v2 : ¬P2 := (fun u => c13 u v9 v15 v19)
                    have v18 : ¬P18 := (fun u => c31 v3 v13 u v19)
                    have v16 : ¬P16 := (fun u => c21 v3 v4 u v18)
                    have v20 : P20 := Classical.byContradiction (fun u => c35 v4 v9 v16 u)
                    exact c70 v7 v9 v19 v20
                ·
                  have v11 : P11 := Classical.byContradiction (fun u => c89 v3 v10 u v12 v14)
                  have v2 : P2 := Classical.byContradiction (fun u => c91 u v3 v10 v12 v14)
                  have v19 : P19 := Classical.byContradiction (fun u => c13 v2 v9 v15 u)
                  have v18 : P18 := Classical.byContradiction (fun u => c17 v2 v13 v15 u)
                  have v16 : P16 := Classical.byContradiction (fun u => c39 v4 v11 u v18)
                  have v20 : ¬P20 := (fun u => c34 v4 v9 v16 u)
                  exact c71 v7 v9 v19 v20
              ·
                have v8 : P8 := Classical.byContradiction (fun u => c92 v6 u v9 v12 v14)
                have v11 : P11 := Classical.byContradiction (fun u => c98 v6 v9 v10 u v14)
                by_cases v3 : P3
                ·
                  by_cases v18 : P18
                  ·
                    have v16 : P16 := Classical.byContradiction (fun u => c20 v3 v4 u v18)
                    have v19 : P19 := Classical.byContradiction (fun u => c31 v3 v13 v18 u)
                    have v17 : P17 := Classical.byContradiction (fun u => c22 v3 v8 u v19)
                    have v20 : ¬P20 := (fun u => c40 v4 v11 v16 u)
                    exact c69 v7 v8 v17 v20
                  ·
                    have v2 : ¬P2 := (fun u => c17 u v13 v15 v18)
                    have v16 : ¬P16 := (fun u => c21 v3 v4 u v18)
                    have v19 : ¬P19 := (fun u => c30 v3 v13 v18 u)
                    have v17 : ¬P17 := (fun u => c23 v3 v8 u v19)
                    have v20 : P20 := Classical.byContradiction (fun u => c41 v4 v11 v16 u)
                    exact c68 v7 v8 v17 v20
                ·
                  have v2 : P2 := Classical.byContradiction (fun u => c91 u v3 v10 v12 v14)
                  have v18 : P18 := Classical.byContradiction (fun u => c17 v2 v13 v15 u)
                  have v19 : P19 := Classical.byContradiction (fun u => c19 v2 v13 v15 u)
                  have v16 : P16 := Classical.byContradiction (fun u => c39 v4 v11 u v18)
                  have v20 : ¬P20 := (fun u => c40 v4 v11 v16 u)
                  have v17 : P17 := Classical.byContradiction (fun u => c66 v7 v8 u v19)
                  exact c69 v7 v8 v17 v20
end DiskFour
namespace DiskFour
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem atlas (F : BitVec 16) (d : Fin 4 → Fin 4 → Bool) (h : Compatible (fun r => F.getLsbD r.val) d) :
    ∃ T : Template, certified T ∧ ∀ r : Fin 16, F.getLsbD r.val = true → covered T r = true := by
  classical
  by_contra bad
  apply contradiction20
    (F.getLsbD 1 = true) (F.getLsbD 2 = true) (F.getLsbD 3 = true) (F.getLsbD 4 = true) (F.getLsbD 5 = true) (F.getLsbD 6 = true) (F.getLsbD 7 = true) (F.getLsbD 8 = true) (F.getLsbD 9 = true) (F.getLsbD 10 = true) (F.getLsbD 11 = true) (F.getLsbD 12 = true) (F.getLsbD 13 = true) (F.getLsbD 14 = true)
    (d 0 1 = true) (d 0 2 = true) (d 0 3 = true) (d 1 2 = true) (d 1 3 = true) (d 2 3 = true)
  · intro hr ht ha hb
    have eq : (d 0 1) = (d 0 2) := h 1 6 0 1 0 2 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    simp [na,hb] at eq
  · intro hr ht ha hb
    have eq : (d 0 1) = (d 0 2) := h 1 6 0 1 0 2 (by decide) (by decide) hr ht
    have nb := Bool.eq_false_iff.mpr hb
    simp [ha,nb] at eq
  · intro hr ht ha hb
    have eq : (d 0 1) = (d 0 3) := h 1 10 0 1 0 3 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    simp [na,hb] at eq
  · intro hr ht ha hb
    have eq : (d 0 1) = (d 0 3) := h 1 10 0 1 0 3 (by decide) (by decide) hr ht
    have nb := Bool.eq_false_iff.mpr hb
    simp [ha,nb] at eq
  · intro hr ht ha hb
    have eq : (d 0 2) = (d 0 3) := h 1 12 0 2 0 3 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    simp [na,hb] at eq
  · intro hr ht ha hb
    have eq : (d 0 2) = (d 0 3) := h 1 12 0 2 0 3 (by decide) (by decide) hr ht
    have nb := Bool.eq_false_iff.mpr hb
    simp [ha,nb] at eq
  · intro hr ht ha hb
    have eq : (d 0 1) = (d 0 2) := h 1 14 0 1 0 2 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    simp [na,hb] at eq
  · intro hr ht ha hb
    have eq : (d 0 1) = (d 0 2) := h 1 14 0 1 0 2 (by decide) (by decide) hr ht
    have nb := Bool.eq_false_iff.mpr hb
    simp [ha,nb] at eq
  · intro hr ht ha hb
    have eq : (d 0 1) = (d 0 3) := h 1 14 0 1 0 3 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    simp [na,hb] at eq
  · intro hr ht ha hb
    have eq : (d 0 1) = (d 0 3) := h 1 14 0 1 0 3 (by decide) (by decide) hr ht
    have nb := Bool.eq_false_iff.mpr hb
    simp [ha,nb] at eq
  · intro hr ht ha hb
    have eq : (!(d 0 1)) = (d 1 2) := h 2 5 1 0 1 2 (by decide) (by decide) hr ht
    simp [ha,hb] at eq
  · intro hr ht ha hb
    have eq : (!(d 0 1)) = (d 1 2) := h 2 5 1 0 1 2 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    have nb := Bool.eq_false_iff.mpr hb
    simp [na,nb] at eq
  · intro hr ht ha hb
    have eq : (!(d 0 1)) = (d 1 3) := h 2 9 1 0 1 3 (by decide) (by decide) hr ht
    simp [ha,hb] at eq
  · intro hr ht ha hb
    have eq : (!(d 0 1)) = (d 1 3) := h 2 9 1 0 1 3 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    have nb := Bool.eq_false_iff.mpr hb
    simp [na,nb] at eq
  · intro hr ht ha hb
    have eq : (d 1 2) = (d 1 3) := h 2 12 1 2 1 3 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    simp [na,hb] at eq
  · intro hr ht ha hb
    have eq : (d 1 2) = (d 1 3) := h 2 12 1 2 1 3 (by decide) (by decide) hr ht
    have nb := Bool.eq_false_iff.mpr hb
    simp [ha,nb] at eq
  · intro hr ht ha hb
    have eq : (!(d 0 1)) = (d 1 2) := h 2 13 1 0 1 2 (by decide) (by decide) hr ht
    simp [ha,hb] at eq
  · intro hr ht ha hb
    have eq : (!(d 0 1)) = (d 1 2) := h 2 13 1 0 1 2 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    have nb := Bool.eq_false_iff.mpr hb
    simp [na,nb] at eq
  · intro hr ht ha hb
    have eq : (!(d 0 1)) = (d 1 3) := h 2 13 1 0 1 3 (by decide) (by decide) hr ht
    simp [ha,hb] at eq
  · intro hr ht ha hb
    have eq : (!(d 0 1)) = (d 1 3) := h 2 13 1 0 1 3 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    have nb := Bool.eq_false_iff.mpr hb
    simp [na,nb] at eq
  · intro hr ht ha hb
    have eq : (d 0 2) = (d 1 2) := h 3 4 0 2 1 2 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    simp [na,hb] at eq
  · intro hr ht ha hb
    have eq : (d 0 2) = (d 1 2) := h 3 4 0 2 1 2 (by decide) (by decide) hr ht
    have nb := Bool.eq_false_iff.mpr hb
    simp [ha,nb] at eq
  · intro hr ht ha hb
    have eq : (d 0 3) = (d 1 3) := h 3 8 0 3 1 3 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    simp [na,hb] at eq
  · intro hr ht ha hb
    have eq : (d 0 3) = (d 1 3) := h 3 8 0 3 1 3 (by decide) (by decide) hr ht
    have nb := Bool.eq_false_iff.mpr hb
    simp [ha,nb] at eq
  · intro hr ht ha hb
    have eq : (d 0 2) = (d 0 3) := h 3 12 0 2 0 3 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    simp [na,hb] at eq
  · intro hr ht ha hb
    have eq : (d 0 2) = (d 0 3) := h 3 12 0 2 0 3 (by decide) (by decide) hr ht
    have nb := Bool.eq_false_iff.mpr hb
    simp [ha,nb] at eq
  · intro hr ht ha hb
    have eq : (d 0 2) = (d 1 2) := h 3 12 0 2 1 2 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    simp [na,hb] at eq
  · intro hr ht ha hb
    have eq : (d 0 2) = (d 1 2) := h 3 12 0 2 1 2 (by decide) (by decide) hr ht
    have nb := Bool.eq_false_iff.mpr hb
    simp [ha,nb] at eq
  · intro hr ht ha hb
    have eq : (d 0 2) = (d 1 3) := h 3 12 0 2 1 3 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    simp [na,hb] at eq
  · intro hr ht ha hb
    have eq : (d 0 2) = (d 1 3) := h 3 12 0 2 1 3 (by decide) (by decide) hr ht
    have nb := Bool.eq_false_iff.mpr hb
    simp [ha,nb] at eq
  · intro hr ht ha hb
    have eq : (d 1 2) = (d 1 3) := h 3 13 1 2 1 3 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    simp [na,hb] at eq
  · intro hr ht ha hb
    have eq : (d 1 2) = (d 1 3) := h 3 13 1 2 1 3 (by decide) (by decide) hr ht
    have nb := Bool.eq_false_iff.mpr hb
    simp [ha,nb] at eq
  · intro hr ht ha hb
    have eq : (d 0 2) = (d 0 3) := h 3 14 0 2 0 3 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    simp [na,hb] at eq
  · intro hr ht ha hb
    have eq : (d 0 2) = (d 0 3) := h 3 14 0 2 0 3 (by decide) (by decide) hr ht
    have nb := Bool.eq_false_iff.mpr hb
    simp [ha,nb] at eq
  · intro hr ht ha hb
    have eq : (!(d 0 2)) = (d 2 3) := h 4 9 2 0 2 3 (by decide) (by decide) hr ht
    simp [ha,hb] at eq
  · intro hr ht ha hb
    have eq : (!(d 0 2)) = (d 2 3) := h 4 9 2 0 2 3 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    have nb := Bool.eq_false_iff.mpr hb
    simp [na,nb] at eq
  · intro hr ht ha hb
    have eq : (!(d 1 2)) = (d 2 3) := h 4 10 2 1 2 3 (by decide) (by decide) hr ht
    simp [ha,hb] at eq
  · intro hr ht ha hb
    have eq : (!(d 1 2)) = (d 2 3) := h 4 10 2 1 2 3 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    have nb := Bool.eq_false_iff.mpr hb
    simp [na,nb] at eq
  · intro hr ht ha hb
    have eq : (!(d 0 2)) = (!(d 1 2)) := h 4 11 2 0 2 1 (by decide) (by decide) hr ht
    have nb := Bool.eq_false_iff.mpr hb
    simp [ha,nb] at eq
  · intro hr ht ha hb
    have eq : (!(d 0 2)) = (!(d 1 2)) := h 4 11 2 0 2 1 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    simp [na,hb] at eq
  · intro hr ht ha hb
    have eq : (!(d 0 2)) = (d 2 3) := h 4 11 2 0 2 3 (by decide) (by decide) hr ht
    simp [ha,hb] at eq
  · intro hr ht ha hb
    have eq : (!(d 0 2)) = (d 2 3) := h 4 11 2 0 2 3 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    have nb := Bool.eq_false_iff.mpr hb
    simp [na,nb] at eq
  · intro hr ht ha hb
    have eq : (d 0 3) = (d 2 3) := h 5 8 0 3 2 3 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    simp [na,hb] at eq
  · intro hr ht ha hb
    have eq : (d 0 3) = (d 2 3) := h 5 8 0 3 2 3 (by decide) (by decide) hr ht
    have nb := Bool.eq_false_iff.mpr hb
    simp [ha,nb] at eq
  · intro hr ht ha hb
    have eq : (d 0 1) = (d 0 3) := h 5 10 0 1 0 3 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    simp [na,hb] at eq
  · intro hr ht ha hb
    have eq : (d 0 1) = (d 0 3) := h 5 10 0 1 0 3 (by decide) (by decide) hr ht
    have nb := Bool.eq_false_iff.mpr hb
    simp [ha,nb] at eq
  · intro hr ht ha hb
    have eq : (d 0 1) = (!(d 1 2)) := h 5 10 0 1 2 1 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    have nb := Bool.eq_false_iff.mpr hb
    simp [na,nb] at eq
  · intro hr ht ha hb
    have eq : (d 0 1) = (!(d 1 2)) := h 5 10 0 1 2 1 (by decide) (by decide) hr ht
    simp [ha,hb] at eq
  · intro hr ht ha hb
    have eq : (d 0 1) = (d 2 3) := h 5 10 0 1 2 3 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    simp [na,hb] at eq
  · intro hr ht ha hb
    have eq : (d 0 1) = (d 2 3) := h 5 10 0 1 2 3 (by decide) (by decide) hr ht
    have nb := Bool.eq_false_iff.mpr hb
    simp [ha,nb] at eq
  · intro hr ht ha hb
    have eq : (!(d 1 2)) = (d 2 3) := h 5 11 2 1 2 3 (by decide) (by decide) hr ht
    simp [ha,hb] at eq
  · intro hr ht ha hb
    have eq : (!(d 1 2)) = (d 2 3) := h 5 11 2 1 2 3 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    have nb := Bool.eq_false_iff.mpr hb
    simp [na,nb] at eq
  · intro hr ht ha hb
    have eq : (d 0 1) = (d 0 3) := h 5 14 0 1 0 3 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    simp [na,hb] at eq
  · intro hr ht ha hb
    have eq : (d 0 1) = (d 0 3) := h 5 14 0 1 0 3 (by decide) (by decide) hr ht
    have nb := Bool.eq_false_iff.mpr hb
    simp [ha,nb] at eq
  · intro hr ht ha hb
    have eq : (d 1 3) = (d 2 3) := h 6 8 1 3 2 3 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    simp [na,hb] at eq
  · intro hr ht ha hb
    have eq : (d 1 3) = (d 2 3) := h 6 8 1 3 2 3 (by decide) (by decide) hr ht
    have nb := Bool.eq_false_iff.mpr hb
    simp [ha,nb] at eq
  · intro hr ht ha hb
    have eq : (!(d 0 1)) = (d 1 3) := h 6 9 1 0 1 3 (by decide) (by decide) hr ht
    simp [ha,hb] at eq
  · intro hr ht ha hb
    have eq : (!(d 0 1)) = (d 1 3) := h 6 9 1 0 1 3 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    have nb := Bool.eq_false_iff.mpr hb
    simp [na,nb] at eq
  · intro hr ht ha hb
    have eq : (!(d 0 1)) = (!(d 0 2)) := h 6 9 1 0 2 0 (by decide) (by decide) hr ht
    have nb := Bool.eq_false_iff.mpr hb
    simp [ha,nb] at eq
  · intro hr ht ha hb
    have eq : (!(d 0 1)) = (!(d 0 2)) := h 6 9 1 0 2 0 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    simp [na,hb] at eq
  · intro hr ht ha hb
    have eq : (!(d 0 1)) = (d 2 3) := h 6 9 1 0 2 3 (by decide) (by decide) hr ht
    simp [ha,hb] at eq
  · intro hr ht ha hb
    have eq : (!(d 0 1)) = (d 2 3) := h 6 9 1 0 2 3 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    have nb := Bool.eq_false_iff.mpr hb
    simp [na,nb] at eq
  · intro hr ht ha hb
    have eq : (!(d 0 2)) = (d 2 3) := h 6 11 2 0 2 3 (by decide) (by decide) hr ht
    simp [ha,hb] at eq
  · intro hr ht ha hb
    have eq : (!(d 0 2)) = (d 2 3) := h 6 11 2 0 2 3 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    have nb := Bool.eq_false_iff.mpr hb
    simp [na,nb] at eq
  · intro hr ht ha hb
    have eq : (!(d 0 1)) = (d 1 3) := h 6 13 1 0 1 3 (by decide) (by decide) hr ht
    simp [ha,hb] at eq
  · intro hr ht ha hb
    have eq : (!(d 0 1)) = (d 1 3) := h 6 13 1 0 1 3 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    have nb := Bool.eq_false_iff.mpr hb
    simp [na,nb] at eq
  · intro hr ht ha hb
    have eq : (d 0 3) = (d 1 3) := h 7 8 0 3 1 3 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    simp [na,hb] at eq
  · intro hr ht ha hb
    have eq : (d 0 3) = (d 1 3) := h 7 8 0 3 1 3 (by decide) (by decide) hr ht
    have nb := Bool.eq_false_iff.mpr hb
    simp [ha,nb] at eq
  · intro hr ht ha hb
    have eq : (d 0 3) = (d 2 3) := h 7 8 0 3 2 3 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    simp [na,hb] at eq
  · intro hr ht ha hb
    have eq : (d 0 3) = (d 2 3) := h 7 8 0 3 2 3 (by decide) (by decide) hr ht
    have nb := Bool.eq_false_iff.mpr hb
    simp [ha,nb] at eq
  · intro hr ht ha hb
    have eq : (d 1 3) = (d 2 3) := h 7 9 1 3 2 3 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    simp [na,hb] at eq
  · intro hr ht ha hb
    have eq : (d 1 3) = (d 2 3) := h 7 9 1 3 2 3 (by decide) (by decide) hr ht
    have nb := Bool.eq_false_iff.mpr hb
    simp [ha,nb] at eq
  · intro hr ht ha hb
    have eq : (d 0 3) = (d 2 3) := h 7 10 0 3 2 3 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    simp [na,hb] at eq
  · intro hr ht ha hb
    have eq : (d 0 3) = (d 2 3) := h 7 10 0 3 2 3 (by decide) (by decide) hr ht
    have nb := Bool.eq_false_iff.mpr hb
    simp [ha,nb] at eq
  · intro hr ht ha hb
    have eq : (d 0 3) = (d 1 3) := h 7 12 0 3 1 3 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    simp [na,hb] at eq
  · intro hr ht ha hb
    have eq : (d 0 3) = (d 1 3) := h 7 12 0 3 1 3 (by decide) (by decide) hr ht
    have nb := Bool.eq_false_iff.mpr hb
    simp [ha,nb] at eq
  · intro hr ht ha hb
    have eq : (d 0 1) = (d 0 2) := h 9 14 0 1 0 2 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    simp [na,hb] at eq
  · intro hr ht ha hb
    have eq : (d 0 1) = (d 0 2) := h 9 14 0 1 0 2 (by decide) (by decide) hr ht
    have nb := Bool.eq_false_iff.mpr hb
    simp [ha,nb] at eq
  · intro hr ht ha hb
    have eq : (!(d 0 1)) = (d 1 2) := h 10 13 1 0 1 2 (by decide) (by decide) hr ht
    simp [ha,hb] at eq
  · intro hr ht ha hb
    have eq : (!(d 0 1)) = (d 1 2) := h 10 13 1 0 1 2 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    have nb := Bool.eq_false_iff.mpr hb
    simp [na,nb] at eq
  · intro hr ht ha hb
    have eq : (d 0 2) = (d 1 2) := h 11 12 0 2 1 2 (by decide) (by decide) hr ht
    have na := Bool.eq_false_iff.mpr ha
    simp [na,hb] at eq
  · intro hr ht ha hb
    have eq : (d 0 2) = (d 1 2) := h 11 12 0 2 1 2 (by decide) (by decide) hr ht
    have nb := Bool.eq_false_iff.mpr hb
    simp [ha,nb] at eq
  · intro n5 n10 n12 n13 n14
    apply bad; refine ⟨t0,good0,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n5 hr).elim | exact (n10 hr).elim | exact (n12 hr).elim | exact (n13 hr).elim | exact (n14 hr).elim
  · intro n2 n10 n12 n13 n14
    apply bad; refine ⟨t1,good1,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n2 hr).elim | exact (n10 hr).elim | exact (n12 hr).elim | exact (n13 hr).elim | exact (n14 hr).elim
  · intro n6 n9 n12 n13 n14
    apply bad; refine ⟨t2,good2,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n6 hr).elim | exact (n9 hr).elim | exact (n12 hr).elim | exact (n13 hr).elim | exact (n14 hr).elim
  · intro n1 n9 n12 n13 n14
    apply bad; refine ⟨t3,good3,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n1 hr).elim | exact (n9 hr).elim | exact (n12 hr).elim | exact (n13 hr).elim | exact (n14 hr).elim
  · intro n2 n6 n12 n13 n14
    apply bad; refine ⟨t4,good4,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n2 hr).elim | exact (n6 hr).elim | exact (n12 hr).elim | exact (n13 hr).elim | exact (n14 hr).elim
  · intro n1 n5 n12 n13 n14
    apply bad; refine ⟨t5,good5,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n1 hr).elim | exact (n5 hr).elim | exact (n12 hr).elim | exact (n13 hr).elim | exact (n14 hr).elim
  · intro n4 n10 n11 n12 n14
    apply bad; refine ⟨t6,good6,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n4 hr).elim | exact (n10 hr).elim | exact (n11 hr).elim | exact (n12 hr).elim | exact (n14 hr).elim
  · intro n3 n10 n11 n12 n14
    apply bad; refine ⟨t7,good7,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n3 hr).elim | exact (n10 hr).elim | exact (n11 hr).elim | exact (n12 hr).elim | exact (n14 hr).elim
  · intro n4 n5 n10 n12 n14
    apply bad; refine ⟨t8,good8,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n4 hr).elim | exact (n5 hr).elim | exact (n10 hr).elim | exact (n12 hr).elim | exact (n14 hr).elim
  · intro n2 n3 n10 n12 n14
    apply bad; refine ⟨t9,good9,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n2 hr).elim | exact (n3 hr).elim | exact (n10 hr).elim | exact (n12 hr).elim | exact (n14 hr).elim
  · intro n6 n8 n9 n12 n14
    apply bad; refine ⟨t10,good10,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n6 hr).elim | exact (n8 hr).elim | exact (n9 hr).elim | exact (n12 hr).elim | exact (n14 hr).elim
  · intro n1 n8 n9 n12 n14
    apply bad; refine ⟨t11,good11,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n1 hr).elim | exact (n8 hr).elim | exact (n9 hr).elim | exact (n12 hr).elim | exact (n14 hr).elim
  · intro n6 n7 n8 n12 n14
    apply bad; refine ⟨t12,good12,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n6 hr).elim | exact (n7 hr).elim | exact (n8 hr).elim | exact (n12 hr).elim | exact (n14 hr).elim
  · intro n3 n6 n7 n12 n14
    apply bad; refine ⟨t13,good13,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n3 hr).elim | exact (n6 hr).elim | exact (n7 hr).elim | exact (n12 hr).elim | exact (n14 hr).elim
  · intro n2 n3 n6 n12 n14
    apply bad; refine ⟨t14,good14,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n2 hr).elim | exact (n3 hr).elim | exact (n6 hr).elim | exact (n12 hr).elim | exact (n14 hr).elim
  · intro n1 n4 n5 n12 n14
    apply bad; refine ⟨t15,good15,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n1 hr).elim | exact (n4 hr).elim | exact (n5 hr).elim | exact (n12 hr).elim | exact (n14 hr).elim
  · intro n6 n9 n10 n11 n14
    apply bad; refine ⟨t16,good16,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n6 hr).elim | exact (n9 hr).elim | exact (n10 hr).elim | exact (n11 hr).elim | exact (n14 hr).elim
  · intro n1 n9 n10 n11 n14
    apply bad; refine ⟨t17,good17,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n1 hr).elim | exact (n9 hr).elim | exact (n10 hr).elim | exact (n11 hr).elim | exact (n14 hr).elim
  · intro n4 n6 n10 n11 n14
    apply bad; refine ⟨t18,good18,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n4 hr).elim | exact (n6 hr).elim | exact (n10 hr).elim | exact (n11 hr).elim | exact (n14 hr).elim
  · intro n1 n3 n10 n11 n14
    apply bad; refine ⟨t19,good19,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n1 hr).elim | exact (n3 hr).elim | exact (n10 hr).elim | exact (n11 hr).elim | exact (n14 hr).elim
  · intro n6 n8 n9 n10 n14
    apply bad; refine ⟨t20,good20,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n6 hr).elim | exact (n8 hr).elim | exact (n9 hr).elim | exact (n10 hr).elim | exact (n14 hr).elim
  · intro n1 n8 n9 n10 n14
    apply bad; refine ⟨t21,good21,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n1 hr).elim | exact (n8 hr).elim | exact (n9 hr).elim | exact (n10 hr).elim | exact (n14 hr).elim
  · intro n6 n7 n8 n10 n14
    apply bad; refine ⟨t22,good22,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n6 hr).elim | exact (n7 hr).elim | exact (n8 hr).elim | exact (n10 hr).elim | exact (n14 hr).elim
  · intro n5 n6 n7 n10 n14
    apply bad; refine ⟨t23,good23,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n5 hr).elim | exact (n6 hr).elim | exact (n7 hr).elim | exact (n10 hr).elim | exact (n14 hr).elim
  · intro n4 n5 n6 n10 n14
    apply bad; refine ⟨t24,good24,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n4 hr).elim | exact (n5 hr).elim | exact (n6 hr).elim | exact (n10 hr).elim | exact (n14 hr).elim
  · intro n1 n2 n3 n10 n14
    apply bad; refine ⟨t25,good25,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n1 hr).elim | exact (n2 hr).elim | exact (n3 hr).elim | exact (n10 hr).elim | exact (n14 hr).elim
  · intro n1 n5 n6 n7 n14
    apply bad; refine ⟨t26,good26,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n1 hr).elim | exact (n5 hr).elim | exact (n6 hr).elim | exact (n7 hr).elim | exact (n14 hr).elim
  · intro n1 n3 n6 n7 n14
    apply bad; refine ⟨t27,good27,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n1 hr).elim | exact (n3 hr).elim | exact (n6 hr).elim | exact (n7 hr).elim | exact (n14 hr).elim
  · intro n1 n4 n5 n6 n14
    apply bad; refine ⟨t28,good28,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n1 hr).elim | exact (n4 hr).elim | exact (n5 hr).elim | exact (n6 hr).elim | exact (n14 hr).elim
  · intro n1 n2 n3 n6 n14
    apply bad; refine ⟨t29,good29,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n1 hr).elim | exact (n2 hr).elim | exact (n3 hr).elim | exact (n6 hr).elim | exact (n14 hr).elim
  · intro n4 n9 n11 n12 n13
    apply bad; refine ⟨t30,good30,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n4 hr).elim | exact (n9 hr).elim | exact (n11 hr).elim | exact (n12 hr).elim | exact (n13 hr).elim
  · intro n3 n9 n11 n12 n13
    apply bad; refine ⟨t31,good31,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n3 hr).elim | exact (n9 hr).elim | exact (n11 hr).elim | exact (n12 hr).elim | exact (n13 hr).elim
  · intro n5 n8 n10 n12 n13
    apply bad; refine ⟨t32,good32,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n5 hr).elim | exact (n8 hr).elim | exact (n10 hr).elim | exact (n12 hr).elim | exact (n13 hr).elim
  · intro n2 n8 n10 n12 n13
    apply bad; refine ⟨t33,good33,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n2 hr).elim | exact (n8 hr).elim | exact (n10 hr).elim | exact (n12 hr).elim | exact (n13 hr).elim
  · intro n4 n6 n9 n12 n13
    apply bad; refine ⟨t34,good34,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n4 hr).elim | exact (n6 hr).elim | exact (n9 hr).elim | exact (n12 hr).elim | exact (n13 hr).elim
  · intro n1 n3 n9 n12 n13
    apply bad; refine ⟨t35,good35,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n1 hr).elim | exact (n3 hr).elim | exact (n9 hr).elim | exact (n12 hr).elim | exact (n13 hr).elim
  · intro n5 n7 n8 n12 n13
    apply bad; refine ⟨t36,good36,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n5 hr).elim | exact (n7 hr).elim | exact (n8 hr).elim | exact (n12 hr).elim | exact (n13 hr).elim
  · intro n3 n5 n7 n12 n13
    apply bad; refine ⟨t37,good37,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n3 hr).elim | exact (n5 hr).elim | exact (n7 hr).elim | exact (n12 hr).elim | exact (n13 hr).elim
  · intro n2 n4 n6 n12 n13
    apply bad; refine ⟨t38,good38,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n2 hr).elim | exact (n4 hr).elim | exact (n6 hr).elim | exact (n12 hr).elim | exact (n13 hr).elim
  · intro n1 n3 n5 n12 n13
    apply bad; refine ⟨t39,good39,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n1 hr).elim | exact (n3 hr).elim | exact (n5 hr).elim | exact (n12 hr).elim | exact (n13 hr).elim
  · intro n5 n9 n10 n11 n13
    apply bad; refine ⟨t40,good40,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n5 hr).elim | exact (n9 hr).elim | exact (n10 hr).elim | exact (n11 hr).elim | exact (n13 hr).elim
  · intro n2 n9 n10 n11 n13
    apply bad; refine ⟨t41,good41,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n2 hr).elim | exact (n9 hr).elim | exact (n10 hr).elim | exact (n11 hr).elim | exact (n13 hr).elim
  · intro n4 n5 n9 n11 n13
    apply bad; refine ⟨t42,good42,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n4 hr).elim | exact (n5 hr).elim | exact (n9 hr).elim | exact (n11 hr).elim | exact (n13 hr).elim
  · intro n2 n3 n9 n11 n13
    apply bad; refine ⟨t43,good43,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n2 hr).elim | exact (n3 hr).elim | exact (n9 hr).elim | exact (n11 hr).elim | exact (n13 hr).elim
  · intro n5 n8 n9 n10 n13
    apply bad; refine ⟨t44,good44,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n5 hr).elim | exact (n8 hr).elim | exact (n9 hr).elim | exact (n10 hr).elim | exact (n13 hr).elim
  · intro n2 n8 n9 n10 n13
    apply bad; refine ⟨t45,good45,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n2 hr).elim | exact (n8 hr).elim | exact (n9 hr).elim | exact (n10 hr).elim | exact (n13 hr).elim
  · intro n5 n7 n8 n9 n13
    apply bad; refine ⟨t46,good46,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n5 hr).elim | exact (n7 hr).elim | exact (n8 hr).elim | exact (n9 hr).elim | exact (n13 hr).elim
  · intro n5 n6 n7 n9 n13
    apply bad; refine ⟨t47,good47,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n5 hr).elim | exact (n6 hr).elim | exact (n7 hr).elim | exact (n9 hr).elim | exact (n13 hr).elim
  · intro n4 n5 n6 n9 n13
    apply bad; refine ⟨t48,good48,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n4 hr).elim | exact (n5 hr).elim | exact (n6 hr).elim | exact (n9 hr).elim | exact (n13 hr).elim
  · intro n1 n2 n3 n9 n13
    apply bad; refine ⟨t49,good49,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n1 hr).elim | exact (n2 hr).elim | exact (n3 hr).elim | exact (n9 hr).elim | exact (n13 hr).elim
  · intro n2 n5 n6 n7 n13
    apply bad; refine ⟨t50,good50,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n2 hr).elim | exact (n5 hr).elim | exact (n6 hr).elim | exact (n7 hr).elim | exact (n13 hr).elim
  · intro n2 n3 n5 n7 n13
    apply bad; refine ⟨t51,good51,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n2 hr).elim | exact (n3 hr).elim | exact (n5 hr).elim | exact (n7 hr).elim | exact (n13 hr).elim
  · intro n2 n4 n5 n6 n13
    apply bad; refine ⟨t52,good52,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n2 hr).elim | exact (n4 hr).elim | exact (n5 hr).elim | exact (n6 hr).elim | exact (n13 hr).elim
  · intro n1 n2 n3 n5 n13
    apply bad; refine ⟨t53,good53,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n1 hr).elim | exact (n2 hr).elim | exact (n3 hr).elim | exact (n5 hr).elim | exact (n13 hr).elim
  · intro n4 n8 n10 n11 n12
    apply bad; refine ⟨t54,good54,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n4 hr).elim | exact (n8 hr).elim | exact (n10 hr).elim | exact (n11 hr).elim | exact (n12 hr).elim
  · intro n3 n8 n10 n11 n12
    apply bad; refine ⟨t55,good55,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n3 hr).elim | exact (n8 hr).elim | exact (n10 hr).elim | exact (n11 hr).elim | exact (n12 hr).elim
  · intro n4 n8 n9 n11 n12
    apply bad; refine ⟨t56,good56,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n4 hr).elim | exact (n8 hr).elim | exact (n9 hr).elim | exact (n11 hr).elim | exact (n12 hr).elim
  · intro n3 n8 n9 n11 n12
    apply bad; refine ⟨t57,good57,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n3 hr).elim | exact (n8 hr).elim | exact (n9 hr).elim | exact (n11 hr).elim | exact (n12 hr).elim
  · intro n4 n5 n8 n10 n12
    apply bad; refine ⟨t58,good58,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n4 hr).elim | exact (n5 hr).elim | exact (n8 hr).elim | exact (n10 hr).elim | exact (n12 hr).elim
  · intro n2 n3 n8 n10 n12
    apply bad; refine ⟨t59,good59,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n2 hr).elim | exact (n3 hr).elim | exact (n8 hr).elim | exact (n10 hr).elim | exact (n12 hr).elim
  · intro n4 n6 n8 n9 n12
    apply bad; refine ⟨t60,good60,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n4 hr).elim | exact (n6 hr).elim | exact (n8 hr).elim | exact (n9 hr).elim | exact (n12 hr).elim
  · intro n1 n3 n8 n9 n12
    apply bad; refine ⟨t61,good61,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n1 hr).elim | exact (n3 hr).elim | exact (n8 hr).elim | exact (n9 hr).elim | exact (n12 hr).elim
  · intro n4 n6 n7 n8 n12
    apply bad; refine ⟨t62,good62,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n4 hr).elim | exact (n6 hr).elim | exact (n7 hr).elim | exact (n8 hr).elim | exact (n12 hr).elim
  · intro n4 n5 n7 n8 n12
    apply bad; refine ⟨t63,good63,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n4 hr).elim | exact (n5 hr).elim | exact (n7 hr).elim | exact (n8 hr).elim | exact (n12 hr).elim
  · intro n3 n4 n6 n7 n12
    apply bad; refine ⟨t64,good64,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n3 hr).elim | exact (n4 hr).elim | exact (n6 hr).elim | exact (n7 hr).elim | exact (n12 hr).elim
  · intro n3 n4 n5 n7 n12
    apply bad; refine ⟨t65,good65,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n3 hr).elim | exact (n4 hr).elim | exact (n5 hr).elim | exact (n7 hr).elim | exact (n12 hr).elim
  · intro n2 n3 n4 n6 n12
    apply bad; refine ⟨t66,good66,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n2 hr).elim | exact (n3 hr).elim | exact (n4 hr).elim | exact (n6 hr).elim | exact (n12 hr).elim
  · intro n1 n3 n4 n5 n12
    apply bad; refine ⟨t67,good67,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n1 hr).elim | exact (n3 hr).elim | exact (n4 hr).elim | exact (n5 hr).elim | exact (n12 hr).elim
  · intro n2 n6 n9 n10 n11
    apply bad; refine ⟨t68,good68,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n2 hr).elim | exact (n6 hr).elim | exact (n9 hr).elim | exact (n10 hr).elim | exact (n11 hr).elim
  · intro n1 n5 n9 n10 n11
    apply bad; refine ⟨t69,good69,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n1 hr).elim | exact (n5 hr).elim | exact (n9 hr).elim | exact (n10 hr).elim | exact (n11 hr).elim
  · intro n3 n7 n8 n10 n11
    apply bad; refine ⟨t70,good70,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n3 hr).elim | exact (n7 hr).elim | exact (n8 hr).elim | exact (n10 hr).elim | exact (n11 hr).elim
  · intro n3 n5 n7 n10 n11
    apply bad; refine ⟨t71,good71,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n3 hr).elim | exact (n5 hr).elim | exact (n7 hr).elim | exact (n10 hr).elim | exact (n11 hr).elim
  · intro n2 n4 n6 n10 n11
    apply bad; refine ⟨t72,good72,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n2 hr).elim | exact (n4 hr).elim | exact (n6 hr).elim | exact (n10 hr).elim | exact (n11 hr).elim
  · intro n1 n3 n5 n10 n11
    apply bad; refine ⟨t73,good73,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n1 hr).elim | exact (n3 hr).elim | exact (n5 hr).elim | exact (n10 hr).elim | exact (n11 hr).elim
  · intro n3 n7 n8 n9 n11
    apply bad; refine ⟨t74,good74,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n3 hr).elim | exact (n7 hr).elim | exact (n8 hr).elim | exact (n9 hr).elim | exact (n11 hr).elim
  · intro n3 n6 n7 n9 n11
    apply bad; refine ⟨t75,good75,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n3 hr).elim | exact (n6 hr).elim | exact (n7 hr).elim | exact (n9 hr).elim | exact (n11 hr).elim
  · intro n2 n3 n6 n9 n11
    apply bad; refine ⟨t76,good76,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n2 hr).elim | exact (n3 hr).elim | exact (n6 hr).elim | exact (n9 hr).elim | exact (n11 hr).elim
  · intro n1 n4 n5 n9 n11
    apply bad; refine ⟨t77,good77,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n1 hr).elim | exact (n4 hr).elim | exact (n5 hr).elim | exact (n9 hr).elim | exact (n11 hr).elim
  · intro n3 n4 n6 n7 n11
    apply bad; refine ⟨t78,good78,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n3 hr).elim | exact (n4 hr).elim | exact (n6 hr).elim | exact (n7 hr).elim | exact (n11 hr).elim
  · intro n3 n4 n5 n7 n11
    apply bad; refine ⟨t79,good79,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n3 hr).elim | exact (n4 hr).elim | exact (n5 hr).elim | exact (n7 hr).elim | exact (n11 hr).elim
  · intro n2 n3 n4 n6 n11
    apply bad; refine ⟨t80,good80,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n2 hr).elim | exact (n3 hr).elim | exact (n4 hr).elim | exact (n6 hr).elim | exact (n11 hr).elim
  · intro n1 n3 n4 n5 n11
    apply bad; refine ⟨t81,good81,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n1 hr).elim | exact (n3 hr).elim | exact (n4 hr).elim | exact (n5 hr).elim | exact (n11 hr).elim
  · intro n2 n6 n8 n9 n10
    apply bad; refine ⟨t82,good82,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n2 hr).elim | exact (n6 hr).elim | exact (n8 hr).elim | exact (n9 hr).elim | exact (n10 hr).elim
  · intro n1 n5 n8 n9 n10
    apply bad; refine ⟨t83,good83,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n1 hr).elim | exact (n5 hr).elim | exact (n8 hr).elim | exact (n9 hr).elim | exact (n10 hr).elim
  · intro n2 n6 n7 n8 n10
    apply bad; refine ⟨t84,good84,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n2 hr).elim | exact (n6 hr).elim | exact (n7 hr).elim | exact (n8 hr).elim | exact (n10 hr).elim
  · intro n2 n3 n7 n8 n10
    apply bad; refine ⟨t85,good85,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n2 hr).elim | exact (n3 hr).elim | exact (n7 hr).elim | exact (n8 hr).elim | exact (n10 hr).elim
  · intro n2 n5 n6 n7 n10
    apply bad; refine ⟨t86,good86,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n2 hr).elim | exact (n5 hr).elim | exact (n6 hr).elim | exact (n7 hr).elim | exact (n10 hr).elim
  · intro n2 n3 n5 n7 n10
    apply bad; refine ⟨t87,good87,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n2 hr).elim | exact (n3 hr).elim | exact (n5 hr).elim | exact (n7 hr).elim | exact (n10 hr).elim
  · intro n2 n4 n5 n6 n10
    apply bad; refine ⟨t88,good88,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n2 hr).elim | exact (n4 hr).elim | exact (n5 hr).elim | exact (n6 hr).elim | exact (n10 hr).elim
  · intro n1 n2 n3 n5 n10
    apply bad; refine ⟨t89,good89,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n1 hr).elim | exact (n2 hr).elim | exact (n3 hr).elim | exact (n5 hr).elim | exact (n10 hr).elim
  · intro n1 n5 n7 n8 n9
    apply bad; refine ⟨t90,good90,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n1 hr).elim | exact (n5 hr).elim | exact (n7 hr).elim | exact (n8 hr).elim | exact (n9 hr).elim
  · intro n1 n3 n7 n8 n9
    apply bad; refine ⟨t91,good91,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n1 hr).elim | exact (n3 hr).elim | exact (n7 hr).elim | exact (n8 hr).elim | exact (n9 hr).elim
  · intro n1 n5 n6 n7 n9
    apply bad; refine ⟨t92,good92,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n1 hr).elim | exact (n5 hr).elim | exact (n6 hr).elim | exact (n7 hr).elim | exact (n9 hr).elim
  · intro n1 n3 n6 n7 n9
    apply bad; refine ⟨t93,good93,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n1 hr).elim | exact (n3 hr).elim | exact (n6 hr).elim | exact (n7 hr).elim | exact (n9 hr).elim
  · intro n1 n4 n5 n6 n9
    apply bad; refine ⟨t94,good94,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n1 hr).elim | exact (n4 hr).elim | exact (n5 hr).elim | exact (n6 hr).elim | exact (n9 hr).elim
  · intro n1 n2 n3 n6 n9
    apply bad; refine ⟨t95,good95,?_⟩
    intro r hr; fin_cases r <;> first | decide | exact (n1 hr).elim | exact (n2 hr).elim | exact (n3 hr).elim | exact (n6 hr).elim | exact (n9 hr).elim
end DiskFour

/-! Every incidence matrix of two finite plane cliques with four rows has a strict line score. -/
noncomputable section
namespace DiskFour
open OMA.S_mo_242171 OMA.R_mo_242171_R1

private def pack (f : Fin 16 → Bool) : BitVec 16 := BitVec.ofBoolListLE [f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10,f 11,f 12,f 13,f 14,f 15]
private theorem pack_get (f : Fin 16 → Bool) (r : Fin 16) : (pack f).getLsbD r.val = f r := by
  fin_cases r <;> rw [pack,BitVec.getLsbD_ofBoolListLE] <;> rfl

private theorem code_exists (P : Fin 4 → Prop) : ∃ r : Fin 16, ∀ i, P i ↔ bit r i = true := by
  classical
  let z : BitVec 4 := BitVec.ofBoolListLE [decide (P 0),decide (P 1),decide (P 2),decide (P 3)]
  refine ⟨z.toFin,?_⟩
  intro i
  change P i ↔ z.toNat.testBit i.val = true
  rw [BitVec.testBit_toNat]
  have h : z.getLsbD i.val = decide (P i) := by dsimp only [z]; fin_cases i <;> rw [BitVec.getLsbD_ofBoolListLE] <;> rfl
  rw [h,decide_eq_true_eq]

theorem four_scores {A B : Finset Plane} (hA : DiamLeOne (A:Set Plane)) (hB : DiamLeOne (B:Set Plane)) (card : A.card = 4) :
    ∃ u a v b : Plane → ℝ, ∀ i ∈ A, ∀ j ∈ B, (dist i j ≤ 1 → 0 < a i + b j + u i*v j) ∧ (1 < dist i j → a i + b j + u i*v j < 0) := by
  classical
  let e := Fintype.equivFinOfCardEq (show Fintype.card A = 4 by simpa using card)
  let u : Fin 4 → Plane := fun i => (e.symm i).val
  let ix (i : Plane) : Fin 4 := if h : i ∈ A then e ⟨i,h⟩ else 0
  have ux (i : Plane) (hi : i ∈ A) : u (ix i) = i := by simp [u,ix,hi]
  obtain ⟨f,d,hf,hd⟩ := geometry_compatible hA hB u (fun i => (e.symm i).property)
  have pa : (fun r : Fin 16 => (pack f).getLsbD r.val) = f := funext (pack_get f)
  obtain ⟨T,good,cover⟩ := atlas (pack f) d (by rw [pa]; exact hd)
  choose r hr using fun j : Plane => code_exists (fun i => N (u i) j)
  refine ⟨fun i => T.u (ix i),fun i => T.a (ix i),fun j => T.v (r j),fun j => T.b (r j),?_⟩
  intro i hi j hj
  have on : (pack f).getLsbD (r j).val = true := by rw [pack_get]; exact (hf _).mpr ⟨j,hj,hr j⟩
  have s := good (r j) (ix i) (cover (r j) on)
  have h := hr j (ix i)
  rw [ux i hi] at h
  change dist i j ≤ 1 ↔ _ at h
  dsimp only
  constructor
  · intro near; rw [if_pos (h.mp near)] at s; exact_mod_cast s
  · intro far
    have neg : bit (r j) (ix i) = false := Bool.eq_false_iff.mpr (fun z => (not_le_of_gt far) (h.mpr z))
    rw [if_neg (by simp [neg])] at s; exact_mod_cast s

theorem H1_verified : OMA.R_mo_242171_R1.H1 := by
  intro A B valid card _ _ _ no
  exact (no (four_scores valid.2.1 valid.2.2 card)).elim

end DiskFour
end

theorem OMA.solution : OMA.R_mo_242171_R1.H1 := by
  exact DiskFour.H1_verified
