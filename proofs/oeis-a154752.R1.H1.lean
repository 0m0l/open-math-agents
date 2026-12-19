import OMAReductions.R_oeis_a154752_R1

/-! Agent: codex
Model: gpt-6.2-astra
-/

namespace OMA.R_oeis_a154752_R1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem finite_case : H1 := by
  intro n hn hn0 hne
  interval_cases n
  · exact Or.inl ⟨1, by decide⟩
  · exact Or.inr ⟨2, 0, by decide, by decide⟩
  · exact Or.inl ⟨2, by decide⟩
  · exact Or.inr ⟨3, 1, by decide, by decide⟩
  · exact Or.inr ⟨5, 0, by decide, by decide⟩
  · exact Or.inl ⟨3, by decide⟩
  · exact Or.inr ⟨7, 0, by decide, by decide⟩
  · exact Or.inr ⟨7, 1, by decide, by decide⟩
  · exact Or.inr ⟨3, 3, by decide, by decide⟩
  · exact Or.inl ⟨4, by decide⟩
  · exact Or.inr ⟨11, 0, by decide, by decide⟩
  · exact Or.inr ⟨11, 1, by decide, by decide⟩
  · exact Or.inr ⟨13, 0, by decide, by decide⟩
  · exact Or.inr ⟨13, 1, by decide, by decide⟩
  · exact Or.inl ⟨5, by decide⟩
  · exact Or.inr ⟨13, 2, by decide, by decide⟩
  · exact Or.inr ⟨17, 0, by decide, by decide⟩
  · exact Or.inr ⟨17, 1, by decide, by decide⟩
  · exact Or.inr ⟨19, 0, by decide, by decide⟩
  · exact Or.inr ⟨19, 1, by decide, by decide⟩
  · exact Or.inl ⟨6, by decide⟩
  · exact Or.inr ⟨19, 2, by decide, by decide⟩
  · exact Or.inr ⟨23, 0, by decide, by decide⟩
  · exact Or.inr ⟨23, 1, by decide, by decide⟩
  · exact Or.inr ⟨19, 3, by decide, by decide⟩
  · exact Or.inr ⟨23, 2, by decide, by decide⟩
  · exact Or.inr ⟨17, 4, by decide, by decide⟩
  · exact Or.inl ⟨7, by decide⟩
  · exact Or.inr ⟨29, 0, by decide, by decide⟩
  · exact Or.inr ⟨29, 1, by decide, by decide⟩
  · exact Or.inr ⟨31, 0, by decide, by decide⟩
  · exact Or.inr ⟨31, 1, by decide, by decide⟩
  · exact Or.inr ⟨23, 4, by decide, by decide⟩
  · exact Or.inr ⟨31, 2, by decide, by decide⟩
  · exact Or.inr ⟨29, 3, by decide, by decide⟩
  · exact Or.inl ⟨8, by decide⟩
  · exact Or.inr ⟨37, 0, by decide, by decide⟩
  · exact Or.inr ⟨37, 1, by decide, by decide⟩
  · exact Or.inr ⟨29, 4, by decide, by decide⟩
  · exact Or.inr ⟨37, 2, by decide, by decide⟩
  · exact Or.inr ⟨41, 0, by decide, by decide⟩
  · exact Or.inr ⟨41, 1, by decide, by decide⟩
  · exact Or.inr ⟨43, 0, by decide, by decide⟩
  · exact Or.inr ⟨43, 1, by decide, by decide⟩
  · exact Or.inl ⟨9, by decide⟩
  · exact Or.inr ⟨43, 2, by decide, by decide⟩
  · exact Or.inr ⟨47, 0, by decide, by decide⟩
  · exact Or.inr ⟨47, 1, by decide, by decide⟩
  · exact Or.inr ⟨43, 3, by decide, by decide⟩
  · exact Or.inr ⟨47, 2, by decide, by decide⟩
  · exact Or.inr ⟨41, 4, by decide, by decide⟩
  · exact Or.inr ⟨37, 5, by decide, by decide⟩
  · exact Or.inr ⟨53, 0, by decide, by decide⟩
  · exact Or.inr ⟨53, 1, by decide, by decide⟩
  · exact Or.inl ⟨10, by decide⟩
  · exact Or.inr ⟨53, 2, by decide, by decide⟩
  · exact Or.inr ⟨47, 4, by decide, by decide⟩
  · exact Or.inr ⟨43, 5, by decide, by decide⟩
  · exact Or.inr ⟨59, 0, by decide, by decide⟩
  · exact Or.inr ⟨59, 1, by decide, by decide⟩
  · exact Or.inr ⟨61, 0, by decide, by decide⟩
  · exact Or.inr ⟨61, 1, by decide, by decide⟩
  · exact Or.inr ⟨53, 4, by decide, by decide⟩
  · exact Or.inr ⟨61, 2, by decide, by decide⟩
  · exact Or.inr ⟨59, 3, by decide, by decide⟩
  · exact Or.inl ⟨11, by decide⟩
  · exact Or.inr ⟨67, 0, by decide, by decide⟩
  · exact Or.inr ⟨67, 1, by decide, by decide⟩
  · exact Or.inr ⟨59, 4, by decide, by decide⟩
  · exact Or.inr ⟨67, 2, by decide, by decide⟩
  · exact Or.inr ⟨71, 0, by decide, by decide⟩
  · exact Or.inr ⟨71, 1, by decide, by decide⟩
  · exact Or.inr ⟨73, 0, by decide, by decide⟩
  · exact Or.inr ⟨73, 1, by decide, by decide⟩
  · exact Or.inr ⟨47, 7, by decide, by decide⟩
  · exact Or.inr ⟨73, 2, by decide, by decide⟩
  · exact Or.inr ⟨71, 3, by decide, by decide⟩
  · exact Or.inl ⟨12, by decide⟩
  · exact Or.inr ⟨79, 0, by decide, by decide⟩
  · exact Or.inr ⟨79, 1, by decide, by decide⟩
  · exact Or.inr ⟨71, 4, by decide, by decide⟩
  · exact Or.inr ⟨79, 2, by decide, by decide⟩
  · exact Or.inr ⟨83, 0, by decide, by decide⟩
  · exact Or.inr ⟨83, 1, by decide, by decide⟩
  · exact Or.inr ⟨79, 3, by decide, by decide⟩
  · exact Or.inr ⟨83, 2, by decide, by decide⟩
  · exact Or.inr ⟨59, 7, by decide, by decide⟩
  · exact Or.inr ⟨73, 5, by decide, by decide⟩
  · exact Or.inr ⟨89, 0, by decide, by decide⟩
  · exact Or.inr ⟨89, 1, by decide, by decide⟩
  · exact Or.inl ⟨13, by decide⟩
  · exact Or.inr ⟨89, 2, by decide, by decide⟩
  · exact Or.inr ⟨83, 4, by decide, by decide⟩
  · exact Or.inr ⟨79, 5, by decide, by decide⟩
  · exact Or.inr ⟨89, 3, by decide, by decide⟩
  · exact Or.inr ⟨41, 10, by decide, by decide⟩
  · exact Or.inr ⟨97, 0, by decide, by decide⟩
  · exact Or.inr ⟨97, 1, by decide, by decide⟩
  · exact Or.inr ⟨89, 4, by decide, by decide⟩
  · exact Or.inr ⟨97, 2, by decide, by decide⟩
  · exact Or.inr ⟨101, 0, by decide, by decide⟩
  · exact Or.inr ⟨101, 1, by decide, by decide⟩
  · exact Or.inr ⟨103, 0, by decide, by decide⟩
  · exact Or.inr ⟨103, 1, by decide, by decide⟩
  · exact Or.inl ⟨14, by decide⟩
  · exact Or.inr ⟨103, 2, by decide, by decide⟩
  · exact Or.inr ⟨107, 0, by decide, by decide⟩
  · exact Or.inr ⟨107, 1, by decide, by decide⟩
  · exact Or.inr ⟨109, 0, by decide, by decide⟩
  · exact Or.inr ⟨109, 1, by decide, by decide⟩
  · exact Or.inr ⟨101, 4, by decide, by decide⟩
  · exact Or.inr ⟨109, 2, by decide, by decide⟩
  · exact Or.inr ⟨113, 0, by decide, by decide⟩
  · exact Or.inr ⟨113, 1, by decide, by decide⟩
  · exact Or.inr ⟨109, 3, by decide, by decide⟩
  · exact Or.inr ⟨113, 2, by decide, by decide⟩
  · exact Or.inr ⟨107, 4, by decide, by decide⟩
  · exact Or.inr ⟨103, 5, by decide, by decide⟩
  · exact Or.inr ⟨113, 3, by decide, by decide⟩
  · exact Or.inl ⟨15, by decide⟩
  · exact Or.inr ⟨43, 12, by decide, by decide⟩
  · exact Or.inr ⟨107, 5, by decide, by decide⟩
  · exact Or.inr ⟨113, 4, by decide, by decide⟩
  · exact Or.inr ⟨109, 5, by decide, by decide⟩
  · exact Or.inr ⟨97, 7, by decide, by decide⟩
  · exact Or.inr ⟨71, 10, by decide, by decide⟩
  · exact Or.inr ⟨127, 0, by decide, by decide⟩
  · exact Or.inr ⟨127, 1, by decide, by decide⟩
  · exact Or.inr ⟨101, 7, by decide, by decide⟩
  · exact Or.inr ⟨127, 2, by decide, by decide⟩
  · exact Or.inr ⟨131, 0, by decide, by decide⟩
  · exact Or.inr ⟨131, 1, by decide, by decide⟩
  · exact Or.inr ⟨127, 3, by decide, by decide⟩
  · exact Or.inr ⟨131, 2, by decide, by decide⟩
  · exact Or.inr ⟨107, 7, by decide, by decide⟩
  · exact Or.inl ⟨16, by decide⟩
  · exact Or.inr ⟨137, 0, by decide, by decide⟩
  · exact Or.inr ⟨137, 1, by decide, by decide⟩
  · exact Or.inr ⟨139, 0, by decide, by decide⟩
  · exact Or.inr ⟨139, 1, by decide, by decide⟩
  · exact Or.inr ⟨131, 4, by decide, by decide⟩
  · exact Or.inr ⟨139, 2, by decide, by decide⟩
  · exact Or.inr ⟨137, 3, by decide, by decide⟩
  · exact Or.inr ⟨89, 10, by decide, by decide⟩
  · exact Or.inr ⟨139, 3, by decide, by decide⟩
  · exact Or.inr ⟨131, 5, by decide, by decide⟩
  · exact Or.inr ⟨137, 4, by decide, by decide⟩
  · exact Or.inr ⟨127, 6, by decide, by decide⟩
  · exact Or.inr ⟨149, 0, by decide, by decide⟩
  · exact Or.inr ⟨149, 1, by decide, by decide⟩
  · exact Or.inr ⟨151, 0, by decide, by decide⟩
  · exact Or.inr ⟨151, 1, by decide, by decide⟩
  · exact Or.inl ⟨17, by decide⟩
  · exact Or.inr ⟨151, 2, by decide, by decide⟩
  · exact Or.inr ⟨149, 3, by decide, by decide⟩
  · exact Or.inr ⟨101, 10, by decide, by decide⟩
  · exact Or.inr ⟨157, 0, by decide, by decide⟩
  · exact Or.inr ⟨157, 1, by decide, by decide⟩
  · exact Or.inr ⟨149, 4, by decide, by decide⟩
  · exact Or.inr ⟨157, 2, by decide, by decide⟩
  · exact Or.inr ⟨151, 4, by decide, by decide⟩
  · exact Or.inr ⟨107, 10, by decide, by decide⟩
  · exact Or.inr ⟨163, 0, by decide, by decide⟩
  · exact Or.inr ⟨163, 1, by decide, by decide⟩
  · exact Or.inr ⟨137, 7, by decide, by decide⟩
  · exact Or.inr ⟨163, 2, by decide, by decide⟩
  · exact Or.inr ⟨167, 0, by decide, by decide⟩
  · exact Or.inr ⟨167, 1, by decide, by decide⟩
  · exact Or.inr ⟨163, 3, by decide, by decide⟩
  · exact Or.inr ⟨167, 2, by decide, by decide⟩
  · exact Or.inl ⟨18, by decide⟩
  · exact Or.inr ⟨157, 5, by decide, by decide⟩
  · exact Or.inr ⟨173, 0, by decide, by decide⟩
  · exact Or.inr ⟨173, 1, by decide, by decide⟩
  · exact Or.inr ⟨139, 8, by decide, by decide⟩
  · exact Or.inr ⟨173, 2, by decide, by decide⟩
  · exact Or.inr ⟨167, 4, by decide, by decide⟩
  · exact Or.inr ⟨163, 5, by decide, by decide⟩
  · exact Or.inr ⟨179, 0, by decide, by decide⟩
  · exact Or.inr ⟨179, 1, by decide, by decide⟩
  · exact Or.inr ⟨181, 0, by decide, by decide⟩
  · exact Or.inr ⟨181, 1, by decide, by decide⟩
  · exact Or.inr ⟨173, 4, by decide, by decide⟩
  · exact Or.inr ⟨181, 2, by decide, by decide⟩
  · exact Or.inr ⟨179, 3, by decide, by decide⟩
  · exact Or.inr ⟨131, 10, by decide, by decide⟩
  · exact Or.inr ⟨181, 3, by decide, by decide⟩
  · exact Or.inr ⟨173, 5, by decide, by decide⟩
  · exact Or.inr ⟨179, 4, by decide, by decide⟩
  · exact Or.inl ⟨19, by decide⟩
  · exact Or.inr ⟨191, 0, by decide, by decide⟩
  · exact Or.inr ⟨191, 1, by decide, by decide⟩
  · exact Or.inr ⟨193, 0, by decide, by decide⟩
  · exact Or.inr ⟨193, 1, by decide, by decide⟩
  · exact Or.inr ⟨167, 7, by decide, by decide⟩
  · exact Or.inr ⟨193, 2, by decide, by decide⟩
  · exact Or.inr ⟨197, 0, by decide, by decide⟩
  · exact Or.inr ⟨197, 1, by decide, by decide⟩
  · exact Or.inr ⟨199, 0, by decide, by decide⟩
  · exact Or.inr ⟨199, 1, by decide, by decide⟩
  · exact Or.inr ⟨191, 4, by decide, by decide⟩
  · exact Or.inr ⟨199, 2, by decide, by decide⟩
  · exact Or.inr ⟨197, 3, by decide, by decide⟩
  · exact Or.inr ⟨149, 10, by decide, by decide⟩
  · exact Or.inr ⟨199, 3, by decide, by decide⟩
  · exact Or.inr ⟨191, 5, by decide, by decide⟩
  · exact Or.inr ⟨197, 4, by decide, by decide⟩
  · exact Or.inr ⟨193, 5, by decide, by decide⟩
  · exact Or.inr ⟨199, 4, by decide, by decide⟩
  · exact Or.inl ⟨20, by decide⟩
  · exact Or.inr ⟨211, 0, by decide, by decide⟩
  · exact Or.inr ⟨211, 1, by decide, by decide⟩
  · exact Or.inr ⟨23, 19, by decide, by decide⟩
  · exact Or.inr ⟨211, 2, by decide, by decide⟩
  · exact Or.inr ⟨179, 8, by decide, by decide⟩
  · exact (hne rfl).elim
  · exact Or.inr ⟨211, 3, by decide, by decide⟩
  · exact Or.inr ⟨197, 6, by decide, by decide⟩
  · exact Or.inr ⟨191, 7, by decide, by decide⟩
  · exact Or.inr ⟨199, 6, by decide, by decide⟩
  · exact Or.inr ⟨211, 4, by decide, by decide⟩
  · exact Or.inr ⟨167, 10, by decide, by decide⟩
  · exact Or.inr ⟨223, 0, by decide, by decide⟩
  · exact Or.inr ⟨223, 1, by decide, by decide⟩
  · exact Or.inr ⟨197, 7, by decide, by decide⟩
  · exact Or.inr ⟨223, 2, by decide, by decide⟩
  · exact Or.inr ⟨227, 0, by decide, by decide⟩
  · exact Or.inr ⟨227, 1, by decide, by decide⟩
  · exact Or.inr ⟨229, 0, by decide, by decide⟩
  · exact Or.inr ⟨229, 1, by decide, by decide⟩
  · exact Or.inl ⟨21, by decide⟩
  · exact Or.inr ⟨229, 2, by decide, by decide⟩
  · exact Or.inr ⟨233, 0, by decide, by decide⟩
  · exact Or.inr ⟨233, 1, by decide, by decide⟩
  · exact Or.inr ⟨229, 3, by decide, by decide⟩
  · exact Or.inr ⟨233, 2, by decide, by decide⟩
  · exact Or.inr ⟨227, 4, by decide, by decide⟩
  · exact Or.inr ⟨223, 5, by decide, by decide⟩
  · exact Or.inr ⟨239, 0, by decide, by decide⟩
  · exact Or.inr ⟨239, 1, by decide, by decide⟩
  · exact Or.inr ⟨241, 0, by decide, by decide⟩
  · exact Or.inr ⟨241, 1, by decide, by decide⟩
  · exact Or.inr ⟨233, 4, by decide, by decide⟩
  · exact Or.inr ⟨241, 2, by decide, by decide⟩
  · exact Or.inr ⟨239, 3, by decide, by decide⟩
  · exact Or.inr ⟨191, 10, by decide, by decide⟩
  · exact Or.inr ⟨241, 3, by decide, by decide⟩
  · exact Or.inr ⟨233, 5, by decide, by decide⟩
  · exact Or.inr ⟨239, 4, by decide, by decide⟩
  · exact Or.inr ⟨229, 6, by decide, by decide⟩
  · exact Or.inr ⟨251, 0, by decide, by decide⟩
  · exact Or.inr ⟨251, 1, by decide, by decide⟩
  · exact Or.inl ⟨22, by decide⟩
  · exact Or.inr ⟨251, 2, by decide, by decide⟩
  · exact Or.inr ⟨227, 7, by decide, by decide⟩
  · exact Or.inr ⟨241, 5, by decide, by decide⟩
  · exact Or.inr ⟨257, 0, by decide, by decide⟩
  · exact Or.inr ⟨257, 1, by decide, by decide⟩
  · exact Or.inr ⟨223, 8, by decide, by decide⟩
  · exact Or.inr ⟨257, 2, by decide, by decide⟩
  · exact Or.inr ⟨251, 4, by decide, by decide⟩
  · exact Or.inr ⟨241, 6, by decide, by decide⟩
  · exact Or.inr ⟨263, 0, by decide, by decide⟩
  · exact Or.inr ⟨263, 1, by decide, by decide⟩
  · exact Or.inr ⟨229, 8, by decide, by decide⟩
  · exact Or.inr ⟨263, 2, by decide, by decide⟩
  · exact Or.inr ⟨257, 4, by decide, by decide⟩
  · exact Or.inr ⟨223, 9, by decide, by decide⟩
  · exact Or.inr ⟨269, 0, by decide, by decide⟩
  · exact Or.inr ⟨269, 1, by decide, by decide⟩
  · exact Or.inr ⟨271, 0, by decide, by decide⟩
  · exact Or.inr ⟨271, 1, by decide, by decide⟩
  · exact Or.inr ⟨263, 4, by decide, by decide⟩
  · exact Or.inr ⟨271, 2, by decide, by decide⟩
  · exact Or.inr ⟨269, 3, by decide, by decide⟩
  · exact Or.inl ⟨23, by decide⟩
  · exact Or.inr ⟨277, 0, by decide, by decide⟩
  · exact Or.inr ⟨277, 1, by decide, by decide⟩
  · exact Or.inr ⟨269, 4, by decide, by decide⟩
  · exact Or.inr ⟨277, 2, by decide, by decide⟩
  · exact Or.inr ⟨281, 0, by decide, by decide⟩
  · exact Or.inr ⟨281, 1, by decide, by decide⟩
  · exact Or.inr ⟨283, 0, by decide, by decide⟩
  · exact Or.inr ⟨283, 1, by decide, by decide⟩
  · exact Or.inr ⟨257, 7, by decide, by decide⟩
  · exact Or.inr ⟨283, 2, by decide, by decide⟩
  · exact Or.inr ⟨281, 3, by decide, by decide⟩
  · exact Or.inr ⟨233, 10, by decide, by decide⟩
  · exact Or.inr ⟨283, 3, by decide, by decide⟩
  · exact Or.inr ⟨269, 6, by decide, by decide⟩
  · exact Or.inr ⟨281, 4, by decide, by decide⟩
  · exact Or.inr ⟨277, 5, by decide, by decide⟩
  · exact Or.inr ⟨293, 0, by decide, by decide⟩
  · exact Or.inr ⟨293, 1, by decide, by decide⟩
  · exact Or.inr ⟨229, 11, by decide, by decide⟩
  · exact Or.inr ⟨293, 2, by decide, by decide⟩
  · exact Or.inr ⟨269, 7, by decide, by decide⟩
  · exact Or.inr ⟨283, 5, by decide, by decide⟩
  · exact Or.inr ⟨293, 3, by decide, by decide⟩
  · exact Or.inl ⟨24, by decide⟩

end OMA.R_oeis_a154752_R1

theorem OMA.solution : OMA.R_oeis_a154752_R1.H1 :=
  OMA.R_oeis_a154752_R1.finite_case
