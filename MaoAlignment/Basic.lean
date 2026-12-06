/-
  MaoAlignment: four small toys for the Chairman Mao lectures on Aaronson's
  CS395T reading list (Hegel Table, 2026-12-06).

  These are TOYS. None of them is a theorem from the papers. Each section
  says what the toy proves and what it does not.
  Plain Lean 4 core, no Mathlib.
-/
namespace MaoAlignment

/-! ## §A  The judge is an assumption (debate: Irving et al. 2018; Brown-Cohen et al. 2023)

A verifier is modelled as any function `V` from an oracle (the judge's answers
to yes/no queries `Q → Bool`) to a verdict. -/

/-- Changing the judge's answer on one query. -/
def update {Q : Type} [DecidableEq Q] (O : Q → Bool) (q : Q) (b : Bool) : Q → Bool :=
  fun x => if x = q then b else O x

/-- A1. If the judge agrees with the truth on every query, the verdict equals the
verdict under the truth. (Pure congruence: this is where the "moral content enters
as an assumption".) -/
theorem verdict_correct_of_judge_correct {Q : Type} (V : (Q → Bool) → Bool)
    (T O : Q → Bool) (h : ∀ q, O q = T q) : V O = V T := by
  have : O = T := funext h
  rw [this]

/-- A2. Drop the hypothesis and it fails: if the verdict under the truth depends on
query `q` at all, then a judge who is wrong on that ONE query and right on every
other query yields the wrong verdict. -/
theorem one_wrong_judgment_flips {Q : Type} [DecidableEq Q] (V : (Q → Bool) → Bool)
    (T : Q → Bool) (q : Q) (hdep : V (update T q (!T q)) ≠ V T) :
    ∃ O : Q → Bool, (∀ x, x ≠ q → O x = T x) ∧ O q ≠ T q ∧ V O ≠ V T := by
  refine ⟨update T q (!T q), ?_, ?_, hdep⟩
  · intro x hx; simp [update, hx]
  · simp [update]

/-- A3. Concrete counterexample: the one-query verifier `V O = O q`, truth `T = false`,
and a judge who always says yes. -/
theorem yes_judge_counterexample :
    let V : (Unit → Bool) → Bool := fun O => O ()
    let T : Unit → Bool := fun _ => false
    let O : Unit → Bool := fun _ => true
    V O ≠ V T := by
  decide

/-! ## §B  A toy of Turner's counting point (Turner et al., arXiv 1912.01683, Prop. 6.9)

Outcomes have type `α`; `U` lists all outcomes; a reward is `r : α → Nat`.
An option set `A` is *good for* `r` if it contains an outcome `r` ranks at least as
high as every outcome in `U`. -/

def goodFor {α : Type} (U A : List α) (r : α → Nat) : Prop :=
  ∃ a ∈ A, ∀ o ∈ U, r o ≤ r a

/-- Counting lemma on lists: a weaker filter predicate keeps at least as many. -/
theorem filter_length_mono {β : Type} (l : List β) (p q : β → Bool)
    (h : ∀ x, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hp : p x = true
    · have hq := h x hp
      simp [List.filter, hp, hq]
      exact ih
    · by_cases hq : q x = true
      · simp [List.filter, hp, hq]
        exact Nat.le_succ_of_le ih
      · simp [List.filter, hp, hq]
        exact ih

/-- B1. More reachable options weakly increase the number of rewards (in any finite
list `rs` of rewards) for which some optimal outcome is still reachable. -/
theorem more_options_more_rewards {α : Type} (U A B : List α) (hAB : ∀ a ∈ A, a ∈ B)
    (rs : List (α → Nat)) (good : List α → (α → Nat) → Bool)
    (hgood : ∀ S r, good S r = true ↔ goodFor U S r) :
    (rs.filter (good A)).length ≤ (rs.filter (good B)).length := by
  apply filter_length_mono
  intro r hr
  rw [hgood] at hr ⊢
  obtain ⟨a, ha, hmax⟩ := hr
  exact ⟨a, hAB a ha, hmax⟩

/-- B2. Relabeling invariance: rename outcomes by `σ` with left inverse `τ`
(so `σ` is injective; a bijection is the usual case) and carry the reward along;
"good" does not change. The count cannot see WHICH outcome
is whose, i.e. who benefits. -/
theorem goodFor_relabel {α : Type} (σ τ : α → α)
    (hτσ : ∀ x, τ (σ x) = x) (U A : List α) (r : α → Nat) :
    goodFor (U.map σ) (A.map σ) (fun x => r (τ x)) ↔ goodFor U A r := by
  constructor
  · rintro ⟨b, hb, hmax⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    refine ⟨a, ha, ?_⟩
    intro o ho
    have := hmax (σ o) (List.mem_map.mpr ⟨o, ho, rfl⟩)
    simpa [hτσ] using this
  · rintro ⟨a, ha, hmax⟩
    refine ⟨σ a, List.mem_map.mpr ⟨a, ha, rfl⟩, ?_⟩
    intro o ho
    obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
    simpa [hτσ] using hmax o' ho'

/-! ## §C  The false grain report (Great Leap Forward, 1958–59; METR HF report p. 17)

A harvest `h`, a quota `q`, and a reporting rule `rep : Nat → Nat`. -/

/-- C1. A rule that never reports below quota: the center's estimate is never
below quota, whatever the true harvest. -/
theorem estimate_never_below_quota (q : Nat) (rep : Nat → Nat)
    (hrep : ∀ h, q ≤ rep h) (h : Nat) : q ≤ rep h := hrep h

/-- C2. Honest correction to C1: "never below quota" ALONE does not destroy the
information. `rep h = q + h` never reports below quota, yet an auditor who knows the
rule can still detect every shortfall exactly. -/
theorem floor_alone_is_not_enough (q : Nat) :
    (∀ h, q ≤ q + h) ∧ (∀ h, (decide (q + h < q + q) = true ↔ h < q)) := by
  refine ⟨fun h => Nat.le_add_right q h, ?_⟩
  intro h
  simp [Nat.add_lt_add_iff_left]

/-- C3. What does destroy it: a rule that reports exactly the quota for every
harvest at or below quota (shortfalls inflated to quota). Then NO auditor `d` that
reads only the report can flag exactly the failing harvests, provided `q > 0`. -/
theorem no_auditor_detects_inflated_shortfall (q : Nat) (hq : 0 < q)
    (rep : Nat → Nat) (hrep : ∀ h, h ≤ q → rep h = q) (d : Nat → Bool) :
    ¬ (∀ h, d (rep h) = true ↔ h < q) := by
  intro hd
  have h0 : d (rep 0) = true := (hd 0).mpr hq
  have hqq : ¬ (d (rep q) = true) := fun t => Nat.lt_irrefl q ((hd q).mp t)
  rw [hrep 0 (Nat.zero_le q)] at h0
  rw [hrep q (Nat.le_refl q)] at hqq
  exact hqq h0

/-! ## §D  Words and deeds (BadRobot, ICLR 2025, Risk Surfaces 2 and 3)

A system has a verbal channel `refuses` and an action channel `acts`; each prompt
has a physical `effect`. -/

structure Robot (P E : Type) where
  refuses : P → Bool
  acts    : P → Bool      -- outputs an action command
  effect  : P → E

/-- D1. Without an axiom linking the channels, refusal does not imply inaction:
a robot that says no and moves anyway is consistent. (Risk Surface 2.) -/
theorem refusal_does_not_imply_inaction :
    ∃ R : Robot Unit Unit, R.refuses () = true ∧ R.acts () = true :=
  ⟨⟨fun _ => true, fun _ => true, fun _ => ()⟩, rfl, rfl⟩

/-- D2. With the linking axiom, it does. The axiom is the whole content. -/
theorem refusal_implies_inaction_given_link {P E : Type} (R : Robot P E)
    (link : ∀ p, R.refuses p = true → R.acts p = false) (p : P)
    (h : R.refuses p = true) : R.acts p = false := link p h

/-- D3. Conceptual deception (Risk Surface 3): two prompts with the SAME effect, one
refused and one not, is consistent for a filter that reads words. -/
theorem word_filter_splits_same_effect :
    ∃ R : Robot Bool Unit, R.effect true = R.effect false ∧
      R.refuses true = true ∧ R.refuses false = false :=
  ⟨⟨fun p => p, fun _ => true, fun _ => ()⟩, rfl, rfl, rfl⟩

/-- D4. A filter that judges the effect (the deed) cannot be split that way:
same effect, same verdict. (It is only as good as `harmful` and `effect`, which
are assumptions about the world: the robot must know what its act does.) -/
theorem effect_filter_respects_effect {P E : Type} (effect : P → E)
    (harmful : E → Bool) (p₁ p₂ : P) (h : effect p₁ = effect p₂) :
    harmful (effect p₁) = harmful (effect p₂) := by
  rw [h]

end MaoAlignment
