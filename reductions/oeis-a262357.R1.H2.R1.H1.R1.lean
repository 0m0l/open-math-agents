import OMAReductions.R_oeis_a262357_R1_H2_R1
import Mathlib

/-
  Explicit witnesses for n ≤ 150 of H1 of oeis-a262357.R1.H2.R1; excluded cases are contradictory.
  The leftover is the same statement for n > 150.
-/

namespace OMA.R_oeis_a262357_R1_H2_R1_H1_R1

open OMA.S_oeis_a262357

private theorem exists_0 (hpos : 0<0) (h4 : ¬4∣0) (hc : (∀ u v : ℕ, 0<u → 0≠u^2+v^2 ∧ 0≠2*u^2+v^2 ∧ 0≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 0 w x y z :=
  absurd hpos (by decide)
private theorem exists_1 (hpos : 0<1) (h4 : ¬4∣1) (hc : (∀ u v : ℕ, 0<u → 1≠u^2+v^2 ∧ 1≠2*u^2+v^2 ∧ 1≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 1 w x y z :=
  have h := hc 1 0 (by decide)
  absurd rfl (h.1 : 1≠1^2+0^2)
private theorem exists_2 (hpos : 0<2) (h4 : ¬4∣2) (hc : (∀ u v : ℕ, 0<u → 2≠u^2+v^2 ∧ 2≠2*u^2+v^2 ∧ 2≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 2 w x y z :=
  have h := hc 1 1 (by decide)
  absurd rfl (h.1 : 2≠1^2+1^2)
private theorem exists_3 (hpos : 0<3) (h4 : ¬4∣3) (hc : (∀ u v : ℕ, 0<u → 3≠u^2+v^2 ∧ 3≠2*u^2+v^2 ∧ 3≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 3 w x y z :=
  have h := hc 1 1 (by decide)
  absurd rfl (h.2.1 : 3≠2*1^2+1^2)
private theorem exists_4 (hpos : 0<4) (h4 : ¬4∣4) (hc : (∀ u v : ℕ, 0<u → 4≠u^2+v^2 ∧ 4≠2*u^2+v^2 ∧ 4≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 4 w x y z :=
  absurd (by decide) h4
private theorem exists_5 (hpos : 0<5) (h4 : ¬4∣5) (hc : (∀ u v : ℕ, 0<u → 5≠u^2+v^2 ∧ 5≠2*u^2+v^2 ∧ 5≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 5 w x y z :=
  have h := hc 1 2 (by decide)
  absurd rfl (h.1 : 5≠1^2+2^2)
private theorem exists_6 (hpos : 0<6) (h4 : ¬4∣6) (hc : (∀ u v : ℕ, 0<u → 6≠u^2+v^2 ∧ 6≠2*u^2+v^2 ∧ 6≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 6 w x y z :=
  have h := hc 1 2 (by decide)
  absurd rfl (h.2.1 : 6≠2*1^2+2^2)
private theorem exists_7 (hpos : 0<7) (h4 : ¬4∣7) (hc : (∀ u v : ℕ, 0<u → 7≠u^2+v^2 ∧ 7≠2*u^2+v^2 ∧ 7≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 7 w x y z :=
  ⟨1, 1, 2, 1, by unfold P; exact ⟨by norm_num, by norm_num, ⟨19, by norm_num⟩⟩⟩
private theorem exists_8 (hpos : 0<8) (h4 : ¬4∣8) (hc : (∀ u v : ℕ, 0<u → 8≠u^2+v^2 ∧ 8≠2*u^2+v^2 ∧ 8≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 8 w x y z :=
  absurd (by decide) h4
private theorem exists_9 (hpos : 0<9) (h4 : ¬4∣9) (hc : (∀ u v : ℕ, 0<u → 9≠u^2+v^2 ∧ 9≠2*u^2+v^2 ∧ 9≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 9 w x y z :=
  have h := hc 1 2 (by decide)
  absurd rfl (h.2.2 : 9≠5*1^2+2^2)
private theorem exists_10 (hpos : 0<10) (h4 : ¬4∣10) (hc : (∀ u v : ℕ, 0<u → 10≠u^2+v^2 ∧ 10≠2*u^2+v^2 ∧ 10≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 10 w x y z :=
  have h := hc 1 3 (by decide)
  absurd rfl (h.1 : 10≠1^2+3^2)
private theorem exists_11 (hpos : 0<11) (h4 : ¬4∣11) (hc : (∀ u v : ℕ, 0<u → 11≠u^2+v^2 ∧ 11≠2*u^2+v^2 ∧ 11≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 11 w x y z :=
  have h := hc 1 3 (by decide)
  absurd rfl (h.2.1 : 11≠2*1^2+3^2)
private theorem exists_12 (hpos : 0<12) (h4 : ¬4∣12) (hc : (∀ u v : ℕ, 0<u → 12≠u^2+v^2 ∧ 12≠2*u^2+v^2 ∧ 12≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 12 w x y z :=
  absurd (by decide) h4
private theorem exists_13 (hpos : 0<13) (h4 : ¬4∣13) (hc : (∀ u v : ℕ, 0<u → 13≠u^2+v^2 ∧ 13≠2*u^2+v^2 ∧ 13≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 13 w x y z :=
  have h := hc 2 3 (by decide)
  absurd rfl (h.1 : 13≠2^2+3^2)
private theorem exists_14 (hpos : 0<14) (h4 : ¬4∣14) (hc : (∀ u v : ℕ, 0<u → 14≠u^2+v^2 ∧ 14≠2*u^2+v^2 ∧ 14≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 14 w x y z :=
  have h := hc 1 3 (by decide)
  absurd rfl (h.2.2 : 14≠5*1^2+3^2)
private theorem exists_15 (hpos : 0<15) (h4 : ¬4∣15) (hc : (∀ u v : ℕ, 0<u → 15≠u^2+v^2 ∧ 15≠2*u^2+v^2 ∧ 15≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 15 w x y z :=
  ⟨1, 3, 2, 1, by unfold P; exact ⟨by norm_num, by norm_num, ⟨23, by norm_num⟩⟩⟩
private theorem exists_16 (hpos : 0<16) (h4 : ¬4∣16) (hc : (∀ u v : ℕ, 0<u → 16≠u^2+v^2 ∧ 16≠2*u^2+v^2 ∧ 16≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 16 w x y z :=
  absurd (by decide) h4
private theorem exists_17 (hpos : 0<17) (h4 : ¬4∣17) (hc : (∀ u v : ℕ, 0<u → 17≠u^2+v^2 ∧ 17≠2*u^2+v^2 ∧ 17≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 17 w x y z :=
  have h := hc 1 4 (by decide)
  absurd rfl (h.1 : 17≠1^2+4^2)
private theorem exists_18 (hpos : 0<18) (h4 : ¬4∣18) (hc : (∀ u v : ℕ, 0<u → 18≠u^2+v^2 ∧ 18≠2*u^2+v^2 ∧ 18≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 18 w x y z :=
  have h := hc 1 4 (by decide)
  absurd rfl (h.2.1 : 18≠2*1^2+4^2)
private theorem exists_19 (hpos : 0<19) (h4 : ¬4∣19) (hc : (∀ u v : ℕ, 0<u → 19≠u^2+v^2 ∧ 19≠2*u^2+v^2 ∧ 19≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 19 w x y z :=
  have h := hc 3 1 (by decide)
  absurd rfl (h.2.1 : 19≠2*3^2+1^2)
private theorem exists_20 (hpos : 0<20) (h4 : ¬4∣20) (hc : (∀ u v : ℕ, 0<u → 20≠u^2+v^2 ∧ 20≠2*u^2+v^2 ∧ 20≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 20 w x y z :=
  absurd (by decide) h4
private theorem exists_21 (hpos : 0<21) (h4 : ¬4∣21) (hc : (∀ u v : ℕ, 0<u → 21≠u^2+v^2 ∧ 21≠2*u^2+v^2 ∧ 21≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 21 w x y z :=
  have h := hc 1 4 (by decide)
  absurd rfl (h.2.2 : 21≠5*1^2+4^2)
private theorem exists_22 (hpos : 0<22) (h4 : ¬4∣22) (hc : (∀ u v : ℕ, 0<u → 22≠u^2+v^2 ∧ 22≠2*u^2+v^2 ∧ 22≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 22 w x y z :=
  have h := hc 3 2 (by decide)
  absurd rfl (h.2.1 : 22≠2*3^2+2^2)
private theorem exists_23 (hpos : 0<23) (h4 : ¬4∣23) (hc : (∀ u v : ℕ, 0<u → 23≠u^2+v^2 ∧ 23≠2*u^2+v^2 ∧ 23≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 23 w x y z :=
  ⟨1, 3, 2, 3, by unfold P; exact ⟨by norm_num, by norm_num, ⟨57, by norm_num⟩⟩⟩
private theorem exists_24 (hpos : 0<24) (h4 : ¬4∣24) (hc : (∀ u v : ℕ, 0<u → 24≠u^2+v^2 ∧ 24≠2*u^2+v^2 ∧ 24≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 24 w x y z :=
  absurd (by decide) h4
private theorem exists_25 (hpos : 0<25) (h4 : ¬4∣25) (hc : (∀ u v : ℕ, 0<u → 25≠u^2+v^2 ∧ 25≠2*u^2+v^2 ∧ 25≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 25 w x y z :=
  have h := hc 3 4 (by decide)
  absurd rfl (h.1 : 25≠3^2+4^2)
private theorem exists_26 (hpos : 0<26) (h4 : ¬4∣26) (hc : (∀ u v : ℕ, 0<u → 26≠u^2+v^2 ∧ 26≠2*u^2+v^2 ∧ 26≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 26 w x y z :=
  have h := hc 1 5 (by decide)
  absurd rfl (h.1 : 26≠1^2+5^2)
private theorem exists_27 (hpos : 0<27) (h4 : ¬4∣27) (hc : (∀ u v : ℕ, 0<u → 27≠u^2+v^2 ∧ 27≠2*u^2+v^2 ∧ 27≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 27 w x y z :=
  have h := hc 1 5 (by decide)
  absurd rfl (h.2.1 : 27≠2*1^2+5^2)
private theorem exists_28 (hpos : 0<28) (h4 : ¬4∣28) (hc : (∀ u v : ℕ, 0<u → 28≠u^2+v^2 ∧ 28≠2*u^2+v^2 ∧ 28≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 28 w x y z :=
  absurd (by decide) h4
private theorem exists_29 (hpos : 0<29) (h4 : ¬4∣29) (hc : (∀ u v : ℕ, 0<u → 29≠u^2+v^2 ∧ 29≠2*u^2+v^2 ∧ 29≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 29 w x y z :=
  have h := hc 2 5 (by decide)
  absurd rfl (h.1 : 29≠2^2+5^2)
private theorem exists_30 (hpos : 0<30) (h4 : ¬4∣30) (hc : (∀ u v : ℕ, 0<u → 30≠u^2+v^2 ∧ 30≠2*u^2+v^2 ∧ 30≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 30 w x y z :=
  have h := hc 1 5 (by decide)
  absurd rfl (h.2.2 : 30≠5*1^2+5^2)
private theorem exists_31 (hpos : 0<31) (h4 : ¬4∣31) (hc : (∀ u v : ℕ, 0<u → 31≠u^2+v^2 ∧ 31≠2*u^2+v^2 ∧ 31≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 31 w x y z :=
  ⟨2, 1, 5, 1, by unfold P; exact ⟨by norm_num, by norm_num, ⟨47, by norm_num⟩⟩⟩
private theorem exists_32 (hpos : 0<32) (h4 : ¬4∣32) (hc : (∀ u v : ℕ, 0<u → 32≠u^2+v^2 ∧ 32≠2*u^2+v^2 ∧ 32≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 32 w x y z :=
  absurd (by decide) h4
private theorem exists_33 (hpos : 0<33) (h4 : ¬4∣33) (hc : (∀ u v : ℕ, 0<u → 33≠u^2+v^2 ∧ 33≠2*u^2+v^2 ∧ 33≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 33 w x y z :=
  have h := hc 2 5 (by decide)
  absurd rfl (h.2.1 : 33≠2*2^2+5^2)
private theorem exists_34 (hpos : 0<34) (h4 : ¬4∣34) (hc : (∀ u v : ℕ, 0<u → 34≠u^2+v^2 ∧ 34≠2*u^2+v^2 ∧ 34≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 34 w x y z :=
  have h := hc 3 5 (by decide)
  absurd rfl (h.1 : 34≠3^2+5^2)
private theorem exists_35 (hpos : 0<35) (h4 : ¬4∣35) (hc : (∀ u v : ℕ, 0<u → 35≠u^2+v^2 ∧ 35≠2*u^2+v^2 ∧ 35≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 35 w x y z :=
  ⟨1, 4, 3, 3, by unfold P; exact ⟨by norm_num, by norm_num, ⟨86, by norm_num⟩⟩⟩
private theorem exists_36 (hpos : 0<36) (h4 : ¬4∣36) (hc : (∀ u v : ℕ, 0<u → 36≠u^2+v^2 ∧ 36≠2*u^2+v^2 ∧ 36≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 36 w x y z :=
  absurd (by decide) h4
private theorem exists_37 (hpos : 0<37) (h4 : ¬4∣37) (hc : (∀ u v : ℕ, 0<u → 37≠u^2+v^2 ∧ 37≠2*u^2+v^2 ∧ 37≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 37 w x y z :=
  have h := hc 1 6 (by decide)
  absurd rfl (h.1 : 37≠1^2+6^2)
private theorem exists_38 (hpos : 0<38) (h4 : ¬4∣38) (hc : (∀ u v : ℕ, 0<u → 38≠u^2+v^2 ∧ 38≠2*u^2+v^2 ∧ 38≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 38 w x y z :=
  have h := hc 1 6 (by decide)
  absurd rfl (h.2.1 : 38≠2*1^2+6^2)
private theorem exists_39 (hpos : 0<39) (h4 : ¬4∣39) (hc : (∀ u v : ℕ, 0<u → 39≠u^2+v^2 ∧ 39≠2*u^2+v^2 ∧ 39≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 39 w x y z :=
  ⟨2, 5, 3, 1, by unfold P; exact ⟨by norm_num, by norm_num, ⟨45, by norm_num⟩⟩⟩
private theorem exists_40 (hpos : 0<40) (h4 : ¬4∣40) (hc : (∀ u v : ℕ, 0<u → 40≠u^2+v^2 ∧ 40≠2*u^2+v^2 ∧ 40≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 40 w x y z :=
  absurd (by decide) h4
private theorem exists_41 (hpos : 0<41) (h4 : ¬4∣41) (hc : (∀ u v : ℕ, 0<u → 41≠u^2+v^2 ∧ 41≠2*u^2+v^2 ∧ 41≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 41 w x y z :=
  have h := hc 1 6 (by decide)
  absurd rfl (h.2.2 : 41≠5*1^2+6^2)
private theorem exists_42 (hpos : 0<42) (h4 : ¬4∣42) (hc : (∀ u v : ℕ, 0<u → 42≠u^2+v^2 ∧ 42≠2*u^2+v^2 ∧ 42≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 42 w x y z :=
  ⟨1, 4, 4, 3, by unfold P; exact ⟨by norm_num, by norm_num, ⟨114, by norm_num⟩⟩⟩
private theorem exists_43 (hpos : 0<43) (h4 : ¬4∣43) (hc : (∀ u v : ℕ, 0<u → 43≠u^2+v^2 ∧ 43≠2*u^2+v^2 ∧ 43≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 43 w x y z :=
  have h := hc 3 5 (by decide)
  absurd rfl (h.2.1 : 43≠2*3^2+5^2)
private theorem exists_44 (hpos : 0<44) (h4 : ¬4∣44) (hc : (∀ u v : ℕ, 0<u → 44≠u^2+v^2 ∧ 44≠2*u^2+v^2 ∧ 44≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 44 w x y z :=
  absurd (by decide) h4
private theorem exists_45 (hpos : 0<45) (h4 : ¬4∣45) (hc : (∀ u v : ℕ, 0<u → 45≠u^2+v^2 ∧ 45≠2*u^2+v^2 ∧ 45≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 45 w x y z :=
  have h := hc 2 5 (by decide)
  absurd rfl (h.2.2 : 45≠5*2^2+5^2)
private theorem exists_46 (hpos : 0<46) (h4 : ¬4∣46) (hc : (∀ u v : ℕ, 0<u → 46≠u^2+v^2 ∧ 46≠2*u^2+v^2 ∧ 46≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 46 w x y z :=
  have h := hc 3 1 (by decide)
  absurd rfl (h.2.2 : 46≠5*3^2+1^2)
private theorem exists_47 (hpos : 0<47) (h4 : ¬4∣47) (hc : (∀ u v : ℕ, 0<u → 47≠u^2+v^2 ∧ 47≠2*u^2+v^2 ∧ 47≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 47 w x y z :=
  ⟨2, 3, 5, 3, by unfold P; exact ⟨by norm_num, by norm_num, ⟨141, by norm_num⟩⟩⟩
private theorem exists_48 (hpos : 0<48) (h4 : ¬4∣48) (hc : (∀ u v : ℕ, 0<u → 48≠u^2+v^2 ∧ 48≠2*u^2+v^2 ∧ 48≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 48 w x y z :=
  absurd (by decide) h4
private theorem exists_49 (hpos : 0<49) (h4 : ¬4∣49) (hc : (∀ u v : ℕ, 0<u → 49≠u^2+v^2 ∧ 49≠2*u^2+v^2 ∧ 49≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 49 w x y z :=
  have h := hc 3 2 (by decide)
  absurd rfl (h.2.2 : 49≠5*3^2+2^2)
private theorem exists_50 (hpos : 0<50) (h4 : ¬4∣50) (hc : (∀ u v : ℕ, 0<u → 50≠u^2+v^2 ∧ 50≠2*u^2+v^2 ∧ 50≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 50 w x y z :=
  have h := hc 1 7 (by decide)
  absurd rfl (h.1 : 50≠1^2+7^2)
private theorem exists_51 (hpos : 0<51) (h4 : ¬4∣51) (hc : (∀ u v : ℕ, 0<u → 51≠u^2+v^2 ∧ 51≠2*u^2+v^2 ∧ 51≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 51 w x y z :=
  have h := hc 1 7 (by decide)
  absurd rfl (h.2.1 : 51≠2*1^2+7^2)
private theorem exists_52 (hpos : 0<52) (h4 : ¬4∣52) (hc : (∀ u v : ℕ, 0<u → 52≠u^2+v^2 ∧ 52≠2*u^2+v^2 ∧ 52≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 52 w x y z :=
  absurd (by decide) h4
private theorem exists_53 (hpos : 0<53) (h4 : ¬4∣53) (hc : (∀ u v : ℕ, 0<u → 53≠u^2+v^2 ∧ 53≠2*u^2+v^2 ∧ 53≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 53 w x y z :=
  have h := hc 2 7 (by decide)
  absurd rfl (h.1 : 53≠2^2+7^2)
private theorem exists_54 (hpos : 0<54) (h4 : ¬4∣54) (hc : (∀ u v : ℕ, 0<u → 54≠u^2+v^2 ∧ 54≠2*u^2+v^2 ∧ 54≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 54 w x y z :=
  have h := hc 1 7 (by decide)
  absurd rfl (h.2.2 : 54≠5*1^2+7^2)
private theorem exists_55 (hpos : 0<55) (h4 : ¬4∣55) (hc : (∀ u v : ℕ, 0<u → 55≠u^2+v^2 ∧ 55≠2*u^2+v^2 ∧ 55≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 55 w x y z :=
  ⟨1, 5, 2, 5, by unfold P; exact ⟨by norm_num, by norm_num, ⟨95, by norm_num⟩⟩⟩
private theorem exists_56 (hpos : 0<56) (h4 : ¬4∣56) (hc : (∀ u v : ℕ, 0<u → 56≠u^2+v^2 ∧ 56≠2*u^2+v^2 ∧ 56≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 56 w x y z :=
  absurd (by decide) h4
private theorem exists_57 (hpos : 0<57) (h4 : ¬4∣57) (hc : (∀ u v : ℕ, 0<u → 57≠u^2+v^2 ∧ 57≠2*u^2+v^2 ∧ 57≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 57 w x y z :=
  have h := hc 2 7 (by decide)
  absurd rfl (h.2.1 : 57≠2*2^2+7^2)
private theorem exists_58 (hpos : 0<58) (h4 : ¬4∣58) (hc : (∀ u v : ℕ, 0<u → 58≠u^2+v^2 ∧ 58≠2*u^2+v^2 ∧ 58≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 58 w x y z :=
  have h := hc 3 7 (by decide)
  absurd rfl (h.1 : 58≠3^2+7^2)
private theorem exists_59 (hpos : 0<59) (h4 : ¬4∣59) (hc : (∀ u v : ℕ, 0<u → 59≠u^2+v^2 ∧ 59≠2*u^2+v^2 ∧ 59≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 59 w x y z :=
  have h := hc 5 3 (by decide)
  absurd rfl (h.2.1 : 59≠2*5^2+3^2)
private theorem exists_60 (hpos : 0<60) (h4 : ¬4∣60) (hc : (∀ u v : ℕ, 0<u → 60≠u^2+v^2 ∧ 60≠2*u^2+v^2 ∧ 60≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 60 w x y z :=
  absurd (by decide) h4
private theorem exists_61 (hpos : 0<61) (h4 : ¬4∣61) (hc : (∀ u v : ℕ, 0<u → 61≠u^2+v^2 ∧ 61≠2*u^2+v^2 ∧ 61≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 61 w x y z :=
  have h := hc 3 4 (by decide)
  absurd rfl (h.2.2 : 61≠5*3^2+4^2)
private theorem exists_62 (hpos : 0<62) (h4 : ¬4∣62) (hc : (∀ u v : ℕ, 0<u → 62≠u^2+v^2 ∧ 62≠2*u^2+v^2 ∧ 62≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 62 w x y z :=
  ⟨2, 7, 3, 0, by unfold P; exact ⟨by norm_num, by norm_num, ⟨49, by norm_num⟩⟩⟩
private theorem exists_63 (hpos : 0<63) (h4 : ¬4∣63) (hc : (∀ u v : ℕ, 0<u → 63≠u^2+v^2 ∧ 63≠2*u^2+v^2 ∧ 63≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 63 w x y z :=
  ⟨2, 3, 1, 7, by unfold P; exact ⟨by norm_num, by norm_num, ⟨89, by norm_num⟩⟩⟩
private theorem exists_64 (hpos : 0<64) (h4 : ¬4∣64) (hc : (∀ u v : ℕ, 0<u → 64≠u^2+v^2 ∧ 64≠2*u^2+v^2 ∧ 64≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 64 w x y z :=
  absurd (by decide) h4
private theorem exists_65 (hpos : 0<65) (h4 : ¬4∣65) (hc : (∀ u v : ℕ, 0<u → 65≠u^2+v^2 ∧ 65≠2*u^2+v^2 ∧ 65≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 65 w x y z :=
  have h := hc 1 8 (by decide)
  absurd rfl (h.1 : 65≠1^2+8^2)
private theorem exists_66 (hpos : 0<66) (h4 : ¬4∣66) (hc : (∀ u v : ℕ, 0<u → 66≠u^2+v^2 ∧ 66≠2*u^2+v^2 ∧ 66≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 66 w x y z :=
  have h := hc 1 8 (by decide)
  absurd rfl (h.2.1 : 66≠2*1^2+8^2)
private theorem exists_67 (hpos : 0<67) (h4 : ¬4∣67) (hc : (∀ u v : ℕ, 0<u → 67≠u^2+v^2 ∧ 67≠2*u^2+v^2 ∧ 67≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 67 w x y z :=
  have h := hc 3 7 (by decide)
  absurd rfl (h.2.1 : 67≠2*3^2+7^2)
private theorem exists_68 (hpos : 0<68) (h4 : ¬4∣68) (hc : (∀ u v : ℕ, 0<u → 68≠u^2+v^2 ∧ 68≠2*u^2+v^2 ∧ 68≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 68 w x y z :=
  absurd (by decide) h4
private theorem exists_69 (hpos : 0<69) (h4 : ¬4∣69) (hc : (∀ u v : ℕ, 0<u → 69≠u^2+v^2 ∧ 69≠2*u^2+v^2 ∧ 69≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 69 w x y z :=
  have h := hc 1 8 (by decide)
  absurd rfl (h.2.2 : 69≠5*1^2+8^2)
private theorem exists_70 (hpos : 0<70) (h4 : ¬4∣70) (hc : (∀ u v : ℕ, 0<u → 70≠u^2+v^2 ∧ 70≠2*u^2+v^2 ∧ 70≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 70 w x y z :=
  have h := hc 3 5 (by decide)
  absurd rfl (h.2.2 : 70≠5*3^2+5^2)
private theorem exists_71 (hpos : 0<71) (h4 : ¬4∣71) (hc : (∀ u v : ℕ, 0<u → 71≠u^2+v^2 ∧ 71≠2*u^2+v^2 ∧ 71≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 71 w x y z :=
  ⟨1, 5, 6, 3, by unfold P; exact ⟨by norm_num, by norm_num, ⟨175, by norm_num⟩⟩⟩
private theorem exists_72 (hpos : 0<72) (h4 : ¬4∣72) (hc : (∀ u v : ℕ, 0<u → 72≠u^2+v^2 ∧ 72≠2*u^2+v^2 ∧ 72≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 72 w x y z :=
  absurd (by decide) h4
private theorem exists_73 (hpos : 0<73) (h4 : ¬4∣73) (hc : (∀ u v : ℕ, 0<u → 73≠u^2+v^2 ∧ 73≠2*u^2+v^2 ∧ 73≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 73 w x y z :=
  have h := hc 3 8 (by decide)
  absurd rfl (h.1 : 73≠3^2+8^2)
private theorem exists_74 (hpos : 0<74) (h4 : ¬4∣74) (hc : (∀ u v : ℕ, 0<u → 74≠u^2+v^2 ∧ 74≠2*u^2+v^2 ∧ 74≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 74 w x y z :=
  have h := hc 5 7 (by decide)
  absurd rfl (h.1 : 74≠5^2+7^2)
private theorem exists_75 (hpos : 0<75) (h4 : ¬4∣75) (hc : (∀ u v : ℕ, 0<u → 75≠u^2+v^2 ∧ 75≠2*u^2+v^2 ∧ 75≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 75 w x y z :=
  have h := hc 5 5 (by decide)
  absurd rfl (h.2.1 : 75≠2*5^2+5^2)
private theorem exists_76 (hpos : 0<76) (h4 : ¬4∣76) (hc : (∀ u v : ℕ, 0<u → 76≠u^2+v^2 ∧ 76≠2*u^2+v^2 ∧ 76≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 76 w x y z :=
  absurd (by decide) h4
private theorem exists_77 (hpos : 0<77) (h4 : ¬4∣77) (hc : (∀ u v : ℕ, 0<u → 77≠u^2+v^2 ∧ 77≠2*u^2+v^2 ∧ 77≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 77 w x y z :=
  ⟨1, 6, 2, 6, by unfold P; exact ⟨by norm_num, by norm_num, ⟨114, by norm_num⟩⟩⟩
private theorem exists_78 (hpos : 0<78) (h4 : ¬4∣78) (hc : (∀ u v : ℕ, 0<u → 78≠u^2+v^2 ∧ 78≠2*u^2+v^2 ∧ 78≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 78 w x y z :=
  ⟨3, 4, 2, 7, by unfold P; exact ⟨by norm_num, by norm_num, ⟨158, by norm_num⟩⟩⟩
private theorem exists_79 (hpos : 0<79) (h4 : ¬4∣79) (hc : (∀ u v : ℕ, 0<u → 79≠u^2+v^2 ∧ 79≠2*u^2+v^2 ∧ 79≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 79 w x y z :=
  ⟨2, 5, 5, 5, by unfold P; exact ⟨by norm_num, by norm_num, ⟨235, by norm_num⟩⟩⟩
private theorem exists_80 (hpos : 0<80) (h4 : ¬4∣80) (hc : (∀ u v : ℕ, 0<u → 80≠u^2+v^2 ∧ 80≠2*u^2+v^2 ∧ 80≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 80 w x y z :=
  absurd (by decide) h4
private theorem exists_81 (hpos : 0<81) (h4 : ¬4∣81) (hc : (∀ u v : ℕ, 0<u → 81≠u^2+v^2 ∧ 81≠2*u^2+v^2 ∧ 81≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 81 w x y z :=
  have h := hc 3 6 (by decide)
  absurd rfl (h.2.2 : 81≠5*3^2+6^2)
private theorem exists_82 (hpos : 0<82) (h4 : ¬4∣82) (hc : (∀ u v : ℕ, 0<u → 82≠u^2+v^2 ∧ 82≠2*u^2+v^2 ∧ 82≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 82 w x y z :=
  have h := hc 1 9 (by decide)
  absurd rfl (h.1 : 82≠1^2+9^2)
private theorem exists_83 (hpos : 0<83) (h4 : ¬4∣83) (hc : (∀ u v : ℕ, 0<u → 83≠u^2+v^2 ∧ 83≠2*u^2+v^2 ∧ 83≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 83 w x y z :=
  have h := hc 1 9 (by decide)
  absurd rfl (h.2.1 : 83≠2*1^2+9^2)
private theorem exists_84 (hpos : 0<84) (h4 : ¬4∣84) (hc : (∀ u v : ℕ, 0<u → 84≠u^2+v^2 ∧ 84≠2*u^2+v^2 ∧ 84≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 84 w x y z :=
  absurd (by decide) h4
private theorem exists_85 (hpos : 0<85) (h4 : ¬4∣85) (hc : (∀ u v : ℕ, 0<u → 85≠u^2+v^2 ∧ 85≠2*u^2+v^2 ∧ 85≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 85 w x y z :=
  have h := hc 2 9 (by decide)
  absurd rfl (h.1 : 85≠2^2+9^2)
private theorem exists_86 (hpos : 0<86) (h4 : ¬4∣86) (hc : (∀ u v : ℕ, 0<u → 86≠u^2+v^2 ∧ 86≠2*u^2+v^2 ∧ 86≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 86 w x y z :=
  have h := hc 1 9 (by decide)
  absurd rfl (h.2.2 : 86≠5*1^2+9^2)
private theorem exists_87 (hpos : 0<87) (h4 : ¬4∣87) (hc : (∀ u v : ℕ, 0<u → 87≠u^2+v^2 ∧ 87≠2*u^2+v^2 ∧ 87≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 87 w x y z :=
  ⟨6, 5, 1, 5, by unfold P; exact ⟨by norm_num, by norm_num, ⟨145, by norm_num⟩⟩⟩
private theorem exists_88 (hpos : 0<88) (h4 : ¬4∣88) (hc : (∀ u v : ℕ, 0<u → 88≠u^2+v^2 ∧ 88≠2*u^2+v^2 ∧ 88≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 88 w x y z :=
  absurd (by decide) h4
private theorem exists_89 (hpos : 0<89) (h4 : ¬4∣89) (hc : (∀ u v : ℕ, 0<u → 89≠u^2+v^2 ∧ 89≠2*u^2+v^2 ∧ 89≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 89 w x y z :=
  have h := hc 2 9 (by decide)
  absurd rfl (h.2.1 : 89≠2*2^2+9^2)
private theorem exists_90 (hpos : 0<90) (h4 : ¬4∣90) (hc : (∀ u v : ℕ, 0<u → 90≠u^2+v^2 ∧ 90≠2*u^2+v^2 ∧ 90≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 90 w x y z :=
  have h := hc 3 9 (by decide)
  absurd rfl (h.1 : 90≠3^2+9^2)
private theorem exists_91 (hpos : 0<91) (h4 : ¬4∣91) (hc : (∀ u v : ℕ, 0<u → 91≠u^2+v^2 ∧ 91≠2*u^2+v^2 ∧ 91≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 91 w x y z :=
  ⟨5, 4, 1, 7, by unfold P; exact ⟨by norm_num, by norm_num, ⟨170, by norm_num⟩⟩⟩
private theorem exists_92 (hpos : 0<92) (h4 : ¬4∣92) (hc : (∀ u v : ℕ, 0<u → 92≠u^2+v^2 ∧ 92≠2*u^2+v^2 ∧ 92≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 92 w x y z :=
  absurd (by decide) h4
private theorem exists_93 (hpos : 0<93) (h4 : ¬4∣93) (hc : (∀ u v : ℕ, 0<u → 93≠u^2+v^2 ∧ 93≠2*u^2+v^2 ∧ 93≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 93 w x y z :=
  ⟨2, 4, 3, 8, by unfold P; exact ⟨by norm_num, by norm_num, ⟨228, by norm_num⟩⟩⟩
private theorem exists_94 (hpos : 0<94) (h4 : ¬4∣94) (hc : (∀ u v : ℕ, 0<u → 94≠u^2+v^2 ∧ 94≠2*u^2+v^2 ∧ 94≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 94 w x y z :=
  have h := hc 3 7 (by decide)
  absurd rfl (h.2.2 : 94≠5*3^2+7^2)
private theorem exists_95 (hpos : 0<95) (h4 : ¬4∣95) (hc : (∀ u v : ℕ, 0<u → 95≠u^2+v^2 ∧ 95≠2*u^2+v^2 ∧ 95≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 95 w x y z :=
  ⟨1, 7, 6, 3, by unfold P; exact ⟨by norm_num, by norm_num, ⟨187, by norm_num⟩⟩⟩
private theorem exists_96 (hpos : 0<96) (h4 : ¬4∣96) (hc : (∀ u v : ℕ, 0<u → 96≠u^2+v^2 ∧ 96≠2*u^2+v^2 ∧ 96≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 96 w x y z :=
  absurd (by decide) h4
private theorem exists_97 (hpos : 0<97) (h4 : ¬4∣97) (hc : (∀ u v : ℕ, 0<u → 97≠u^2+v^2 ∧ 97≠2*u^2+v^2 ∧ 97≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 97 w x y z :=
  have h := hc 4 9 (by decide)
  absurd rfl (h.1 : 97≠4^2+9^2)
private theorem exists_98 (hpos : 0<98) (h4 : ¬4∣98) (hc : (∀ u v : ℕ, 0<u → 98≠u^2+v^2 ∧ 98≠2*u^2+v^2 ∧ 98≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 98 w x y z :=
  have h := hc 7 7 (by decide)
  absurd rfl (h.1 : 98≠7^2+7^2)
private theorem exists_99 (hpos : 0<99) (h4 : ¬4∣99) (hc : (∀ u v : ℕ, 0<u → 99≠u^2+v^2 ∧ 99≠2*u^2+v^2 ∧ 99≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 99 w x y z :=
  have h := hc 3 9 (by decide)
  absurd rfl (h.2.1 : 99≠2*3^2+9^2)
private theorem exists_100 (hpos : 0<100) (h4 : ¬4∣100) (hc : (∀ u v : ℕ, 0<u → 100≠u^2+v^2 ∧ 100≠2*u^2+v^2 ∧ 100≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 100 w x y z :=
  absurd (by decide) h4
private theorem exists_101 (hpos : 0<101) (h4 : ¬4∣101) (hc : (∀ u v : ℕ, 0<u → 101≠u^2+v^2 ∧ 101≠2*u^2+v^2 ∧ 101≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 101 w x y z :=
  have h := hc 1 10 (by decide)
  absurd rfl (h.1 : 101≠1^2+10^2)
private theorem exists_102 (hpos : 0<102) (h4 : ¬4∣102) (hc : (∀ u v : ℕ, 0<u → 102≠u^2+v^2 ∧ 102≠2*u^2+v^2 ∧ 102≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 102 w x y z :=
  have h := hc 1 10 (by decide)
  absurd rfl (h.2.1 : 102≠2*1^2+10^2)
private theorem exists_103 (hpos : 0<103) (h4 : ¬4∣103) (hc : (∀ u v : ℕ, 0<u → 103≠u^2+v^2 ∧ 103≠2*u^2+v^2 ∧ 103≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 103 w x y z :=
  ⟨1, 7, 2, 7, by unfold P; exact ⟨by norm_num, by norm_num, ⟨133, by norm_num⟩⟩⟩
private theorem exists_104 (hpos : 0<104) (h4 : ¬4∣104) (hc : (∀ u v : ℕ, 0<u → 104≠u^2+v^2 ∧ 104≠2*u^2+v^2 ∧ 104≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 104 w x y z :=
  absurd (by decide) h4
private theorem exists_105 (hpos : 0<105) (h4 : ¬4∣105) (hc : (∀ u v : ℕ, 0<u → 105≠u^2+v^2 ∧ 105≠2*u^2+v^2 ∧ 105≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 105 w x y z :=
  have h := hc 1 10 (by decide)
  absurd rfl (h.2.2 : 105≠5*1^2+10^2)
private theorem exists_106 (hpos : 0<106) (h4 : ¬4∣106) (hc : (∀ u v : ℕ, 0<u → 106≠u^2+v^2 ∧ 106≠2*u^2+v^2 ∧ 106≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 106 w x y z :=
  have h := hc 5 9 (by decide)
  absurd rfl (h.1 : 106≠5^2+9^2)
private theorem exists_107 (hpos : 0<107) (h4 : ¬4∣107) (hc : (∀ u v : ℕ, 0<u → 107≠u^2+v^2 ∧ 107≠2*u^2+v^2 ∧ 107≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 107 w x y z :=
  have h := hc 7 3 (by decide)
  absurd rfl (h.2.1 : 107≠2*7^2+3^2)
private theorem exists_108 (hpos : 0<108) (h4 : ¬4∣108) (hc : (∀ u v : ℕ, 0<u → 108≠u^2+v^2 ∧ 108≠2*u^2+v^2 ∧ 108≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 108 w x y z :=
  absurd (by decide) h4
private theorem exists_109 (hpos : 0<109) (h4 : ¬4∣109) (hc : (∀ u v : ℕ, 0<u → 109≠u^2+v^2 ∧ 109≠2*u^2+v^2 ∧ 109≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 109 w x y z :=
  have h := hc 3 10 (by decide)
  absurd rfl (h.1 : 109≠3^2+10^2)
private theorem exists_110 (hpos : 0<110) (h4 : ¬4∣110) (hc : (∀ u v : ℕ, 0<u → 110≠u^2+v^2 ∧ 110≠2*u^2+v^2 ∧ 110≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 110 w x y z :=
  ⟨1, 8, 3, 6, by unfold P; exact ⟨by norm_num, by norm_num, ⟨172, by norm_num⟩⟩⟩
private theorem exists_111 (hpos : 0<111) (h4 : ¬4∣111) (hc : (∀ u v : ℕ, 0<u → 111≠u^2+v^2 ∧ 111≠2*u^2+v^2 ∧ 111≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 111 w x y z :=
  ⟨1, 9, 2, 5, by unfold P; exact ⟨by norm_num, by norm_num, ⟨101, by norm_num⟩⟩⟩
private theorem exists_112 (hpos : 0<112) (h4 : ¬4∣112) (hc : (∀ u v : ℕ, 0<u → 112≠u^2+v^2 ∧ 112≠2*u^2+v^2 ∧ 112≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 112 w x y z :=
  absurd (by decide) h4
private theorem exists_113 (hpos : 0<113) (h4 : ¬4∣113) (hc : (∀ u v : ℕ, 0<u → 113≠u^2+v^2 ∧ 113≠2*u^2+v^2 ∧ 113≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 113 w x y z :=
  have h := hc 4 9 (by decide)
  absurd rfl (h.2.1 : 113≠2*4^2+9^2)
private theorem exists_114 (hpos : 0<114) (h4 : ¬4∣114) (hc : (∀ u v : ℕ, 0<u → 114≠u^2+v^2 ∧ 114≠2*u^2+v^2 ∧ 114≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 114 w x y z :=
  have h := hc 5 8 (by decide)
  absurd rfl (h.2.1 : 114≠2*5^2+8^2)
private theorem exists_115 (hpos : 0<115) (h4 : ¬4∣115) (hc : (∀ u v : ℕ, 0<u → 115≠u^2+v^2 ∧ 115≠2*u^2+v^2 ∧ 115≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 115 w x y z :=
  ⟨1, 8, 5, 5, by unfold P; exact ⟨by norm_num, by norm_num, ⟨242, by norm_num⟩⟩⟩
private theorem exists_116 (hpos : 0<116) (h4 : ¬4∣116) (hc : (∀ u v : ℕ, 0<u → 116≠u^2+v^2 ∧ 116≠2*u^2+v^2 ∧ 116≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 116 w x y z :=
  absurd (by decide) h4
private theorem exists_117 (hpos : 0<117) (h4 : ¬4∣117) (hc : (∀ u v : ℕ, 0<u → 117≠u^2+v^2 ∧ 117≠2*u^2+v^2 ∧ 117≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 117 w x y z :=
  have h := hc 6 9 (by decide)
  absurd rfl (h.1 : 117≠6^2+9^2)
private theorem exists_118 (hpos : 0<118) (h4 : ¬4∣118) (hc : (∀ u v : ℕ, 0<u → 118≠u^2+v^2 ∧ 118≠2*u^2+v^2 ∧ 118≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 118 w x y z :=
  have h := hc 3 10 (by decide)
  absurd rfl (h.2.1 : 118≠2*3^2+10^2)
private theorem exists_119 (hpos : 0<119) (h4 : ¬4∣119) (hc : (∀ u v : ℕ, 0<u → 119≠u^2+v^2 ∧ 119≠2*u^2+v^2 ∧ 119≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 119 w x y z :=
  ⟨5, 9, 2, 3, by unfold P; exact ⟨by norm_num, by norm_num, ⟨105, by norm_num⟩⟩⟩
private theorem exists_120 (hpos : 0<120) (h4 : ¬4∣120) (hc : (∀ u v : ℕ, 0<u → 120≠u^2+v^2 ∧ 120≠2*u^2+v^2 ∧ 120≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 120 w x y z :=
  absurd (by decide) h4
private theorem exists_121 (hpos : 0<121) (h4 : ¬4∣121) (hc : (∀ u v : ℕ, 0<u → 121≠u^2+v^2 ∧ 121≠2*u^2+v^2 ∧ 121≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 121 w x y z :=
  have h := hc 6 7 (by decide)
  absurd rfl (h.2.1 : 121≠2*6^2+7^2)
private theorem exists_122 (hpos : 0<122) (h4 : ¬4∣122) (hc : (∀ u v : ℕ, 0<u → 122≠u^2+v^2 ∧ 122≠2*u^2+v^2 ∧ 122≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 122 w x y z :=
  have h := hc 1 11 (by decide)
  absurd rfl (h.1 : 122≠1^2+11^2)
private theorem exists_123 (hpos : 0<123) (h4 : ¬4∣123) (hc : (∀ u v : ℕ, 0<u → 123≠u^2+v^2 ∧ 123≠2*u^2+v^2 ∧ 123≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 123 w x y z :=
  have h := hc 1 11 (by decide)
  absurd rfl (h.2.1 : 123≠2*1^2+11^2)
private theorem exists_124 (hpos : 0<124) (h4 : ¬4∣124) (hc : (∀ u v : ℕ, 0<u → 124≠u^2+v^2 ∧ 124≠2*u^2+v^2 ∧ 124≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 124 w x y z :=
  absurd (by decide) h4
private theorem exists_125 (hpos : 0<125) (h4 : ¬4∣125) (hc : (∀ u v : ℕ, 0<u → 125≠u^2+v^2 ∧ 125≠2*u^2+v^2 ∧ 125≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 125 w x y z :=
  have h := hc 2 11 (by decide)
  absurd rfl (h.1 : 125≠2^2+11^2)
private theorem exists_126 (hpos : 0<126) (h4 : ¬4∣126) (hc : (∀ u v : ℕ, 0<u → 126≠u^2+v^2 ∧ 126≠2*u^2+v^2 ∧ 126≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 126 w x y z :=
  have h := hc 1 11 (by decide)
  absurd rfl (h.2.2 : 126≠5*1^2+11^2)
private theorem exists_127 (hpos : 0<127) (h4 : ¬4∣127) (hc : (∀ u v : ℕ, 0<u → 127≠u^2+v^2 ∧ 127≠2*u^2+v^2 ∧ 127≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 127 w x y z :=
  ⟨2, 7, 5, 7, by unfold P; exact ⟨by norm_num, by norm_num, ⟨329, by norm_num⟩⟩⟩
private theorem exists_128 (hpos : 0<128) (h4 : ¬4∣128) (hc : (∀ u v : ℕ, 0<u → 128≠u^2+v^2 ∧ 128≠2*u^2+v^2 ∧ 128≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 128 w x y z :=
  absurd (by decide) h4
private theorem exists_129 (hpos : 0<129) (h4 : ¬4∣129) (hc : (∀ u v : ℕ, 0<u → 129≠u^2+v^2 ∧ 129≠2*u^2+v^2 ∧ 129≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 129 w x y z :=
  have h := hc 2 11 (by decide)
  absurd rfl (h.2.1 : 129≠2*2^2+11^2)
private theorem exists_130 (hpos : 0<130) (h4 : ¬4∣130) (hc : (∀ u v : ℕ, 0<u → 130≠u^2+v^2 ∧ 130≠2*u^2+v^2 ∧ 130≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 130 w x y z :=
  have h := hc 3 11 (by decide)
  absurd rfl (h.1 : 130≠3^2+11^2)
private theorem exists_131 (hpos : 0<131) (h4 : ¬4∣131) (hc : (∀ u v : ℕ, 0<u → 131≠u^2+v^2 ∧ 131≠2*u^2+v^2 ∧ 131≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 131 w x y z :=
  have h := hc 5 9 (by decide)
  absurd rfl (h.2.1 : 131≠2*5^2+9^2)
private theorem exists_132 (hpos : 0<132) (h4 : ¬4∣132) (hc : (∀ u v : ℕ, 0<u → 132≠u^2+v^2 ∧ 132≠2*u^2+v^2 ∧ 132≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 132 w x y z :=
  absurd (by decide) h4
private theorem exists_133 (hpos : 0<133) (h4 : ¬4∣133) (hc : (∀ u v : ℕ, 0<u → 133≠u^2+v^2 ∧ 133≠2*u^2+v^2 ∧ 133≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 133 w x y z :=
  ⟨1, 8, 2, 8, by unfold P; exact ⟨by norm_num, by norm_num, ⟨152, by norm_num⟩⟩⟩
private theorem exists_134 (hpos : 0<134) (h4 : ¬4∣134) (hc : (∀ u v : ℕ, 0<u → 134≠u^2+v^2 ∧ 134≠2*u^2+v^2 ∧ 134≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 134 w x y z :=
  have h := hc 5 3 (by decide)
  absurd rfl (h.2.2 : 134≠5*5^2+3^2)
private theorem exists_135 (hpos : 0<135) (h4 : ¬4∣135) (hc : (∀ u v : ℕ, 0<u → 135≠u^2+v^2 ∧ 135≠2*u^2+v^2 ∧ 135≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 135 w x y z :=
  ⟨3, 9, 6, 3, by unfold P; exact ⟨by norm_num, by norm_num, ⟨207, by norm_num⟩⟩⟩
private theorem exists_136 (hpos : 0<136) (h4 : ¬4∣136) (hc : (∀ u v : ℕ, 0<u → 136≠u^2+v^2 ∧ 136≠2*u^2+v^2 ∧ 136≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 136 w x y z :=
  absurd (by decide) h4
private theorem exists_137 (hpos : 0<137) (h4 : ¬4∣137) (hc : (∀ u v : ℕ, 0<u → 137≠u^2+v^2 ∧ 137≠2*u^2+v^2 ∧ 137≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 137 w x y z :=
  have h := hc 4 11 (by decide)
  absurd rfl (h.1 : 137≠4^2+11^2)
private theorem exists_138 (hpos : 0<138) (h4 : ¬4∣138) (hc : (∀ u v : ℕ, 0<u → 138≠u^2+v^2 ∧ 138≠2*u^2+v^2 ∧ 138≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 138 w x y z :=
  ⟨1, 11, 0, 4, by unfold P; exact ⟨by norm_num, by norm_num, ⟨21, by norm_num⟩⟩⟩
private theorem exists_139 (hpos : 0<139) (h4 : ¬4∣139) (hc : (∀ u v : ℕ, 0<u → 139≠u^2+v^2 ∧ 139≠2*u^2+v^2 ∧ 139≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 139 w x y z :=
  have h := hc 3 11 (by decide)
  absurd rfl (h.2.1 : 139≠2*3^2+11^2)
private theorem exists_140 (hpos : 0<140) (h4 : ¬4∣140) (hc : (∀ u v : ℕ, 0<u → 140≠u^2+v^2 ∧ 140≠2*u^2+v^2 ∧ 140≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 140 w x y z :=
  absurd (by decide) h4
private theorem exists_141 (hpos : 0<141) (h4 : ¬4∣141) (hc : (∀ u v : ℕ, 0<u → 141≠u^2+v^2 ∧ 141≠2*u^2+v^2 ∧ 141≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 141 w x y z :=
  have h := hc 2 11 (by decide)
  absurd rfl (h.2.2 : 141≠5*2^2+11^2)
private theorem exists_142 (hpos : 0<142) (h4 : ¬4∣142) (hc : (∀ u v : ℕ, 0<u → 142≠u^2+v^2 ∧ 142≠2*u^2+v^2 ∧ 142≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 142 w x y z :=
  ⟨4, 6, 3, 9, by unfold P; exact ⟨by norm_num, by norm_num, ⟨294, by norm_num⟩⟩⟩
private theorem exists_143 (hpos : 0<143) (h4 : ¬4∣143) (hc : (∀ u v : ℕ, 0<u → 143≠u^2+v^2 ∧ 143≠2*u^2+v^2 ∧ 143≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 143 w x y z :=
  ⟨2, 9, 7, 3, by unfold P; exact ⟨by norm_num, by norm_num, ⟨237, by norm_num⟩⟩⟩
private theorem exists_144 (hpos : 0<144) (h4 : ¬4∣144) (hc : (∀ u v : ℕ, 0<u → 144≠u^2+v^2 ∧ 144≠2*u^2+v^2 ∧ 144≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 144 w x y z :=
  absurd (by decide) h4
private theorem exists_145 (hpos : 0<145) (h4 : ¬4∣145) (hc : (∀ u v : ℕ, 0<u → 145≠u^2+v^2 ∧ 145≠2*u^2+v^2 ∧ 145≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 145 w x y z :=
  have h := hc 1 12 (by decide)
  absurd rfl (h.1 : 145≠1^2+12^2)
private theorem exists_146 (hpos : 0<146) (h4 : ¬4∣146) (hc : (∀ u v : ℕ, 0<u → 146≠u^2+v^2 ∧ 146≠2*u^2+v^2 ∧ 146≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 146 w x y z :=
  have h := hc 1 12 (by decide)
  absurd rfl (h.2.1 : 146≠2*1^2+12^2)
private theorem exists_147 (hpos : 0<147) (h4 : ¬4∣147) (hc : (∀ u v : ℕ, 0<u → 147≠u^2+v^2 ∧ 147≠2*u^2+v^2 ∧ 147≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 147 w x y z :=
  have h := hc 7 7 (by decide)
  absurd rfl (h.2.1 : 147≠2*7^2+7^2)
private theorem exists_148 (hpos : 0<148) (h4 : ¬4∣148) (hc : (∀ u v : ℕ, 0<u → 148≠u^2+v^2 ∧ 148≠2*u^2+v^2 ∧ 148≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 148 w x y z :=
  absurd (by decide) h4
private theorem exists_149 (hpos : 0<149) (h4 : ¬4∣149) (hc : (∀ u v : ℕ, 0<u → 149≠u^2+v^2 ∧ 149≠2*u^2+v^2 ∧ 149≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 149 w x y z :=
  have h := hc 1 12 (by decide)
  absurd rfl (h.2.2 : 149≠5*1^2+12^2)
private theorem exists_150 (hpos : 0<150) (h4 : ¬4∣150) (hc : (∀ u v : ℕ, 0<u → 150≠u^2+v^2 ∧ 150≠2*u^2+v^2 ∧ 150≠5*u^2+v^2)) : ∃ w x y z : ℕ, P 150 w x y z :=
  have h := hc 5 10 (by decide)
  absurd rfl (h.2.1 : 150≠2*5^2+10^2)
private theorem exists_block_0_19 (n : ℕ) (hlo : 0 ≤ n) (hhi : n ≤ 19) (hpos : 0<n) (h4 : ¬4∣n) (hc : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_1 hpos h4 hc
  · exact exists_2 hpos h4 hc
  · exact exists_3 hpos h4 hc
  · exact exists_4 hpos h4 hc
  · exact exists_5 hpos h4 hc
  · exact exists_6 hpos h4 hc
  · exact exists_7 hpos h4 hc
  · exact exists_8 hpos h4 hc
  · exact exists_9 hpos h4 hc
  · exact exists_10 hpos h4 hc
  · exact exists_11 hpos h4 hc
  · exact exists_12 hpos h4 hc
  · exact exists_13 hpos h4 hc
  · exact exists_14 hpos h4 hc
  · exact exists_15 hpos h4 hc
  · exact exists_16 hpos h4 hc
  · exact exists_17 hpos h4 hc
  · exact exists_18 hpos h4 hc
  · exact exists_19 hpos h4 hc
private theorem exists_block_20_39 (n : ℕ) (hlo : 20 ≤ n) (hhi : n ≤ 39) (hpos : 0<n) (h4 : ¬4∣n) (hc : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_20 hpos h4 hc
  · exact exists_21 hpos h4 hc
  · exact exists_22 hpos h4 hc
  · exact exists_23 hpos h4 hc
  · exact exists_24 hpos h4 hc
  · exact exists_25 hpos h4 hc
  · exact exists_26 hpos h4 hc
  · exact exists_27 hpos h4 hc
  · exact exists_28 hpos h4 hc
  · exact exists_29 hpos h4 hc
  · exact exists_30 hpos h4 hc
  · exact exists_31 hpos h4 hc
  · exact exists_32 hpos h4 hc
  · exact exists_33 hpos h4 hc
  · exact exists_34 hpos h4 hc
  · exact exists_35 hpos h4 hc
  · exact exists_36 hpos h4 hc
  · exact exists_37 hpos h4 hc
  · exact exists_38 hpos h4 hc
  · exact exists_39 hpos h4 hc
private theorem exists_block_40_59 (n : ℕ) (hlo : 40 ≤ n) (hhi : n ≤ 59) (hpos : 0<n) (h4 : ¬4∣n) (hc : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_40 hpos h4 hc
  · exact exists_41 hpos h4 hc
  · exact exists_42 hpos h4 hc
  · exact exists_43 hpos h4 hc
  · exact exists_44 hpos h4 hc
  · exact exists_45 hpos h4 hc
  · exact exists_46 hpos h4 hc
  · exact exists_47 hpos h4 hc
  · exact exists_48 hpos h4 hc
  · exact exists_49 hpos h4 hc
  · exact exists_50 hpos h4 hc
  · exact exists_51 hpos h4 hc
  · exact exists_52 hpos h4 hc
  · exact exists_53 hpos h4 hc
  · exact exists_54 hpos h4 hc
  · exact exists_55 hpos h4 hc
  · exact exists_56 hpos h4 hc
  · exact exists_57 hpos h4 hc
  · exact exists_58 hpos h4 hc
  · exact exists_59 hpos h4 hc
private theorem exists_block_60_79 (n : ℕ) (hlo : 60 ≤ n) (hhi : n ≤ 79) (hpos : 0<n) (h4 : ¬4∣n) (hc : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_60 hpos h4 hc
  · exact exists_61 hpos h4 hc
  · exact exists_62 hpos h4 hc
  · exact exists_63 hpos h4 hc
  · exact exists_64 hpos h4 hc
  · exact exists_65 hpos h4 hc
  · exact exists_66 hpos h4 hc
  · exact exists_67 hpos h4 hc
  · exact exists_68 hpos h4 hc
  · exact exists_69 hpos h4 hc
  · exact exists_70 hpos h4 hc
  · exact exists_71 hpos h4 hc
  · exact exists_72 hpos h4 hc
  · exact exists_73 hpos h4 hc
  · exact exists_74 hpos h4 hc
  · exact exists_75 hpos h4 hc
  · exact exists_76 hpos h4 hc
  · exact exists_77 hpos h4 hc
  · exact exists_78 hpos h4 hc
  · exact exists_79 hpos h4 hc
private theorem exists_block_80_99 (n : ℕ) (hlo : 80 ≤ n) (hhi : n ≤ 99) (hpos : 0<n) (h4 : ¬4∣n) (hc : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_80 hpos h4 hc
  · exact exists_81 hpos h4 hc
  · exact exists_82 hpos h4 hc
  · exact exists_83 hpos h4 hc
  · exact exists_84 hpos h4 hc
  · exact exists_85 hpos h4 hc
  · exact exists_86 hpos h4 hc
  · exact exists_87 hpos h4 hc
  · exact exists_88 hpos h4 hc
  · exact exists_89 hpos h4 hc
  · exact exists_90 hpos h4 hc
  · exact exists_91 hpos h4 hc
  · exact exists_92 hpos h4 hc
  · exact exists_93 hpos h4 hc
  · exact exists_94 hpos h4 hc
  · exact exists_95 hpos h4 hc
  · exact exists_96 hpos h4 hc
  · exact exists_97 hpos h4 hc
  · exact exists_98 hpos h4 hc
  · exact exists_99 hpos h4 hc
private theorem exists_block_100_119 (n : ℕ) (hlo : 100 ≤ n) (hhi : n ≤ 119) (hpos : 0<n) (h4 : ¬4∣n) (hc : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_100 hpos h4 hc
  · exact exists_101 hpos h4 hc
  · exact exists_102 hpos h4 hc
  · exact exists_103 hpos h4 hc
  · exact exists_104 hpos h4 hc
  · exact exists_105 hpos h4 hc
  · exact exists_106 hpos h4 hc
  · exact exists_107 hpos h4 hc
  · exact exists_108 hpos h4 hc
  · exact exists_109 hpos h4 hc
  · exact exists_110 hpos h4 hc
  · exact exists_111 hpos h4 hc
  · exact exists_112 hpos h4 hc
  · exact exists_113 hpos h4 hc
  · exact exists_114 hpos h4 hc
  · exact exists_115 hpos h4 hc
  · exact exists_116 hpos h4 hc
  · exact exists_117 hpos h4 hc
  · exact exists_118 hpos h4 hc
  · exact exists_119 hpos h4 hc
private theorem exists_block_120_139 (n : ℕ) (hlo : 120 ≤ n) (hhi : n ≤ 139) (hpos : 0<n) (h4 : ¬4∣n) (hc : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_120 hpos h4 hc
  · exact exists_121 hpos h4 hc
  · exact exists_122 hpos h4 hc
  · exact exists_123 hpos h4 hc
  · exact exists_124 hpos h4 hc
  · exact exists_125 hpos h4 hc
  · exact exists_126 hpos h4 hc
  · exact exists_127 hpos h4 hc
  · exact exists_128 hpos h4 hc
  · exact exists_129 hpos h4 hc
  · exact exists_130 hpos h4 hc
  · exact exists_131 hpos h4 hc
  · exact exists_132 hpos h4 hc
  · exact exists_133 hpos h4 hc
  · exact exists_134 hpos h4 hc
  · exact exists_135 hpos h4 hc
  · exact exists_136 hpos h4 hc
  · exact exists_137 hpos h4 hc
  · exact exists_138 hpos h4 hc
  · exact exists_139 hpos h4 hc
private theorem exists_block_140_150 (n : ℕ) (hlo : 140 ≤ n) (hhi : n ≤ 150) (hpos : 0<n) (h4 : ¬4∣n) (hc : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_140 hpos h4 hc
  · exact exists_141 hpos h4 hc
  · exact exists_142 hpos h4 hc
  · exact exists_143 hpos h4 hc
  · exact exists_144 hpos h4 hc
  · exact exists_145 hpos h4 hc
  · exact exists_146 hpos h4 hc
  · exact exists_147 hpos h4 hc
  · exact exists_148 hpos h4 hc
  · exact exists_149 hpos h4 hc
  · exact exists_150 hpos h4 hc

private theorem exists_of_range (n : ℕ) (hlo : 0 ≤ n) (hN : n ≤ 150) (hpos : 0<n) (h4 : ¬4∣n) (hc : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
  rcases Nat.lt_or_ge n 20 with h20 | h20
  · exact exists_block_0_19 n hlo (Nat.lt_succ_iff.mp h20) hpos h4 hc
  rcases Nat.lt_or_ge n 40 with h40 | h40
  · exact exists_block_20_39 n h20 (Nat.lt_succ_iff.mp h40) hpos h4 hc
  rcases Nat.lt_or_ge n 60 with h60 | h60
  · exact exists_block_40_59 n h40 (Nat.lt_succ_iff.mp h60) hpos h4 hc
  rcases Nat.lt_or_ge n 80 with h80 | h80
  · exact exists_block_60_79 n h60 (Nat.lt_succ_iff.mp h80) hpos h4 hc
  rcases Nat.lt_or_ge n 100 with h100 | h100
  · exact exists_block_80_99 n h80 (Nat.lt_succ_iff.mp h100) hpos h4 hc
  rcases Nat.lt_or_ge n 120 with h120 | h120
  · exact exists_block_100_119 n h100 (Nat.lt_succ_iff.mp h120) hpos h4 hc
  rcases Nat.lt_or_ge n 140 with h140 | h140
  · exact exists_block_120_139 n h120 (Nat.lt_succ_iff.mp h140) hpos h4 hc
  exact exists_block_140_150 n h140 hN hpos h4 hc

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → 0<n → ¬4∣n → (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2) → ∃ w x y z : ℕ, P n w x y z

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → 0<n → ¬4∣n → (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2) → ∃ w x y z : ℕ, P n w x y z

theorem H1_holds : H1 := by
  intro n hN hpos h4 hc
  exact exists_of_range n (Nat.zero_le n) hN hpos h4 hc

theorem main : H1 → H2 → OMA.R_oeis_a262357_R1_H2_R1.H1 := by
  intro h1 h2 n hpos h4 hc
  rcases Nat.lt_or_ge 150 n with h | h
  · exact h2 n h hpos h4 hc
  · exact h1 n h hpos h4 hc

end OMA.R_oeis_a262357_R1_H2_R1_H1_R1
