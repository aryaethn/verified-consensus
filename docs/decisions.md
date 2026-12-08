# Design rationale

This file gives the reasons behind the design choices of the model and of the repository, and states only the
rules that hold now. The per-statement detail is in the mapping (`docs/goldilocks-mapping.md`) and the per-check
detail in `TRUST.md`.

## Finite healing windows pin maximum height and top status

The generic healing milestone's `FrameWindow` pins `hmax = M`, the equivalence
`hmax = hj + 1 ↔ isTop`, and `J` whenever `isTop` holds. It does not pin the
head-height floor or exclude contests from the top case. The frame key is
`frameKey = 2 * hmax + [hmax = hj + 1]`.

This is a milestone restatement, not an equivalence of the old and new premises.
It excludes mixed contest(h)/gap(h+1) windows and top contest windows with varying
`J`, while admitting same-maximum, common-`J` clean/contest toggles. Leaf 8's
remaining-round bound is weaker in the two contest rows: 1 becomes 2 at the
snapshot height, and 0 becomes 1 one height above it. Four keys suffice for the
new arithmetic; the existing five-key `resetSlots` budget stays unchanged.
The heal margin follows the four-attempt real-time reset bound (§"Contract numbers").

The reason is that constant floor and clean-root kind alone do not keep a
proposal's viable branch fixed across a contest-to-gap transition. The replacement
window records the maximum height and the justification-root information needed
by the report-follow proof. Each replacement supplier must be proved or explicitly
listed as open; a changed premise is not evidence for its supplier. This restatement
is adopted together with the P-U run and frame rules, not independently on the
stock run. The trusted review statement is unchanged.

The proposal-height obligation requires the pre-proposal maximum minus one to
bound the returned proposal height, and the pre-proposal justification height
to be strictly smaller than that height. Report membership keeps its tree
condition and uses ancestry from the accepted finalization `F`, the frame's only
root. The protocol reference is `specs/goldilocks/tex/shared/fg.tex`, §Finality
caches and frame: the viability test, descendant guard, and `fg_to_ac` frame.

## Correctness and the review statements

- **A correct protocol is a fixed property table.** The generic layers define a correct protocol
  (`CorrectProtocol`) as a fixed table of properties, each with a fixed regime; an instance supplies only numbers.
  The precise protocol properties live in the instance's statements. Reason: a reviewer reads one definition for
  every protocol, and an instance cannot tailor what "correct" means to what it can prove.
- **Three layers.** L0 is the problem (what a correct protocol is), L1 the model (a generic execution engine), L2
  the shape (a protocol skeleton compiled to the model). The network is part of L0, as a communication log, and L1
  proves once that its log is faithful (`LogFaithful`), so no instance reproves delivery.
- **Names say which is correctness and which is the obligations.** `CorrectProtocol` (with its lemmas
  `CorrectProtocol.*`) is correctness; `ShapeObligations` (`Spec/Shape/Obligations.lean`, field `.correct`) is the
  set of obligations a shape meets; the review statement `Review.ObligationsSufficient` says that meeting the
  obligations gives a correct protocol. The families are `Model.ProtocolFamily` and `Shape.ChainShapeFamily`.
- **The regimes' meaning.** Healthy means full participation with faults below the contract's β bound,
  and selected committees below βK. Liveness premises tolerate one bad proposer slot per window
  (`ProgressTolerant`). Sleepy stress asks for every awake bound `k ≥ 2` with `θ·(k + 1) < k`.
  Available and stable monotonicity are conditional, final monotonicity is unconditional. `available` may
  bind to `ac_confirmed`.
- **Profiles are checked labels, not property sets.** `Profile` names three standard capability sets:
  `ebbAndFlow` (final, stable, available), `bft` (final only) and `available` (available and stable).
  `Profile.Matches p O` fixes the provided capabilities exactly (not a lower bound, so an all-three protocol cannot
  be reviewed as BFT), compares capabilities only (the output type is not fixed and outputs may alias: Goldilocks
  serves available and stable by `confirmed`) and is not exhaustive (an available-only schema matches no profile
  and stays covered by `ShapeObligations` and `CorrectProtocol`). An endpoint states its profile with
  `ShapeObligationsAs p F K := p.Matches O ∧ ShapeObligations F K`; the Goldilocks endpoint `MeetsObligations` is
  `ShapeObligationsAs .ebbAndFlow`, a restatement of the unlabelled endpoint since its schema decides the label.
  `CorrectProtocol`, `Behaviour`, `Realizable` and `ObligationsSufficient` are unchanged, with one generic review
  statement: the table already selects its rows from the schema. So a BFT protocol keeps final monotonicity on
  every network, final accountability in every environment and healthy liveness, and an available protocol keeps
  for its available and stable outputs sleepy safety and liveness (`sleepySafe`, `sleepyLive`), outage
  persistence of the stable output (`persists`), healthy liveness (`healthyLive`) and healed safety (`healedSafe`):
  it need not be safe under asynchrony, but it recovers after it. Reason: a
  reviewer sees the advertised capability set checked in the endpoint, while what is claimed of each capability
  stays one fixed table.
- **The ordinary regime witnesses are not gated by the provided outputs.** The `sleepy`, `healthy` and `outage`
  witnesses of `Realizable` and `RealizableActive` show that the regimes can occur and do not depend on which
  outputs are provided; they are asked at every capability and index. Only the sleepy stress witness and the
  bad-proposer witness are gated by the provided outputs. Reason: gating the ordinary witnesses by profile would
  drop non-vacuity obligations without adding a claim.
- **`stable := final` is not a correct choice**: stable must be sleepy-live.
- **The outage regime is η-sleepy, and its end acts as GST**: after an outage, every after-GST property applies.
- **Per-slot proposer selection in the skeleton.** `Skeleton.proposerSel : Slot → SelSpec n`, so that a shape can
  fix its schedule (`fun s => .fixed {p s}`) or leave the choice to the run (`fun _ => .sized 1`).
  `ProgressReq.Fits (.recur _)` is `∀ s, proposerSel s = .sized 1`: a recurrence fits only a run-chosen proposer. A
  `.fixed` schedule arm was rejected because the bad-proposer witness of `regimes_realizable` (`badSel`: a faulty
  proposer at the periodic slots `s % P = P − 1`) needs a schedule-side condition: under a round-robin schedule with
  period coprime to `P` those slots visit every validator, so the witness would need everyone faulty, and a
  constant schedule has no witness at all. With the per-slot condition `regimes_realizable` stays proved (its
  witnesses specialise the fitting hypothesis per slot). The Goldilocks skeleton uses `fun _ => .sized 1` with the
  run's proposer `runProposer`, so its `.recur` progress patterns fit.
- **A generic time grid.** `TimeGrid` supplies an absolute positive slot length, and the skeleton supplies duty
  offsets in time units. Neither depends on the network delay generically; each instance constructs them from its
  public parameters. The generic progress and realizability proofs need only a positive slot length, not scaling
  or divisibility by the delay.
- **Ordered duty batches.** A selected protocol duty returns an ordered list of candidates, each signed by its own
  key in the candidate's role (`candidateRole`, by default the duty's role; §"Committee modelling"). `releaseAll`
  checks each candidate against the holdings left by the successful earlier
  candidates; a rejection does not retry or reorder the batch. This permits a same-event parent-wrapper
  publication before a child's dependency check. Shape `pollBatch` defaults to the optional poll as a zero-or-one
  list, and the other shape handlers likewise compile to zero-or-one lists. No network or realizability premise
  depends on it, and delivery clocks need no change: `lastClock_deliver` and `now_eq_lastClock` establish the
  receipt time from event order.
- **Own membership is known at `init` only.** `Protocol.init` and `ChainShape.init` receive the node's own role
  membership; `restore` receives only the own key, what `durable` kept and the restart time. The selection is fixed
  before execution, so the membership given at `init` is the membership at every later restart: a protocol that
  needs it after a restart keeps it in its durable state (`Durable`). Goldilocks does so: `acRestart` carries
  `mayVote`.

## Network and delivery

- **The normal-delivery rule.** An honest send at `t` is held at `dl a` by every honest node awake throughout
  `[a, dl a]`, for every `a ≥ t`; a node that wakes at `u` gets the message by its deadline from `u`.
- **Half-open delivery.** `CommLog.PSync` and `SyncUntil` hold a message strictly before the bound: deadlines
  `max a g + ΔAC − 1` and `a + ΔAC − 1` (and `− 1` for rows), the paper's `[τ, max(τ, w) + Δ)`. So the
  Goldilocks transport has the protocol delays equal to the engine delays (`Δ_p = Δ_e`, `ΔF_p = ΔF_e`;
  `Setup.params`, `protoFGDelay`). The earlier inclusive form needed `Δ_p = Δ_e + 1`, whose extra unit only
  converted the inclusive engine endpoint to the strict node endpoint and budgeted no relay delay; half-open
  delivery makes it unnecessary.
  - `Realizable` and `RealizableActive` quantify over `ΔAC > 1` and `ΔFG > 1`: at a delay of `1`, half-open
    delivery is same-time delivery, which no protocol-agnostic eager log meets. Behaviour still covers every
    delay `≥ 1`.
  - Direction: `Delivers` at `dl − 1` implies it at `dl`, so `PSync`, `SyncUntil` and `OutageNet` are strictly
    stronger premises than in the inclusive form, and with them `Sleepy`, `Healthy`, `Outage` and the prefix lemmas;
    every Behaviour row, and so `CorrectProtocol`, `ObligationsSufficient` and `MeetsObligations`, is weaker at each
    fixed delay (it covers the runs that deliver by `Δ − 1`). This is the paper's reading.
- **Two delay bounds.** `Env` and `Model.Public` carry the message bound `ΔAC` and the row bound `ΔFG`,
  both positive; neither bounds the other. The log carries the protocol's message class (`CommLog.fgAtt`, filled
  only from `Protocol.isFGAtt` by `Model.Run.log` and `Model.tagLog`). `Delivers` serves rows within
  `ΔFG` (`fgAtts`) and every other message and every transaction within `ΔAC` (`msgs`, `txs`). So no statement may
  claim a block or a vote within `ΔFG`, and when `ΔFG < ΔAC` rows may overtake blocks.
  - Only `System.Healthy` relates the two, by `ΔFG ≤ fgDelay·ΔAC` (`Params.fgDelay`, a plain `ΔAC`-coefficient: an
    upper envelope for the coefficients, never a deadline; a larger bound weakens the premise). Sleepy and Outage
    carry no ratio and so cover every `ΔFG > 0`: a weaker premise, stronger claims.
  - Goldilocks rows are the standalone attestations and the relay wrappers of attestations only. A mixed relay
    wrapper (attestations with a block or a vote) and the empty wrapper are delivered within `ΔAC`, so
    attestations bundled with a block reach the others within `ΔAC`.
    ePBS classifies the same way (`Wire.isFGAtt`): a signed FG attestation object, and an unsigned relay
    wrapper (`.forwarded`) whose nonempty contents are all signed FG attestation objects. Unlike Goldilocks, the
    carried attestation objects may themselves carry objects, as ePBS ingest does not require them to be empty.
- **The node-level attestation clause has no lower bound, and node premises assume `Δ ≤ Δ_F`.** `AttDeliveredBy`
  has no `τ₀ ≤ time k`: a processing of the attestation before its signing or admission counts. Reason: an honest
  node forwards an admitted attestation as the same object, and L0 counts an earlier receipt (`CommLog.Held`), so a
  node can hold it from before the admission and receive nothing after it; an attestation's processing is never
  refused and the pool keeps it, so an earlier processing is as good. Blocks and messages keep the lower bound: they
  are forwarded in fresh wrappers, and an earlier receipt of a block can be refused.
  - `SyncOn` carries `delta_le : Δ ≤ Δ_F` (claims §"Parameters" assumes `Δ_F ≥ Δ`): an attestation
    admitted from a block leaves in the block's relay wrapper, which is not a row and is served within
    `Δ`. So the node statements built on it (`SyncRun`, `GSTRun`, `SleepyRun`, `HealthyRun`, `HSShared`, the
    Persist, Run, Service and healing rows) cover only `Δ ≤ Δ_F`, the paper's range. No proof reads `delta_le`; the
    consumers of the clause read signings only.
  - The generic L0 two-bound network stays unordered. The full network transports (`PSync ⇒ GSTRun`,
    `SyncUntil ⇒ SyncBefore`, `PSync 0 ⇒ SyncRun`) are not stated; each would take `Δ ≤ Δ_F` as a hypothesis, and
    with the lower bound gone it would owe no signer provenance for attestations.
  - `MeetsObligations` needs no `Δ ≤ Δ_F`: `SyncOn` and `SyncRun` are outside the elaborated closure of
    `MeetsObligations` and of Solution.
  - Rejected: restricting the clause to signings (it drops the forwarding of admitted attestations) and a local
    `max Δ Δ_F` deadline for admissions (two attestation fields).
- **A delivery is a raw arrival.** There is no delivery-readiness condition in `ExecutionValid`: a delivery is a
  raw arrival into the total `process` handler and the log, independently of dependency readiness or consensus
  admission. Buffering and retries belong to the family; there is no engine buffer, no extra event kind and no
  replay of `seen`. So valid runs only increase, Behaviour and the shape claims only strengthen, and the
  poisoned-dependency exclusion is closed by construction. Do not infer monotonicity of `CorrectProtocol` for an
  arbitrary system from that inclusion alone: its witnesses are existential. The canonical runs still prove
  `Adequate`, `Realizable` and `RealizableActive` (including `regimes_realizable`), prefix closure still uses
  truncation, and `Run.canonical_delivery_ready` proves that the canonical witnesses also satisfy the
  incoming-readiness condition. Goldilocks's carried parent-chain processing needs no admission premise.
- **Dependencies guard outgoing releases.** One monotone holdings policy governs release: the engine releases a
  candidate only when its dependencies are already held. The predicate is decidable and depends only on the
  holdings and the object, which preserves rehashing invariance; neither it nor the protocol handlers receives the
  hash function. Other instances use the unrestricted policy. The canonical scheduler keeps first releases rather
  than last duplicates, which preserves dependency order at the same timestamps.
  - Goldilocks's fresh child forwarding wrapper depends on the complete same-origin signed parent wrapper, not
    merely a raw parent hash. Carried references are recursively processed, not inert pointers. The pre-envelope
    dependency must already be held; nesting it in the current envelope does not satisfy the requirement. Unlike
    the earlier `depsS`, the policy does not require `parentFG.isSome`: accepted-parent and timely-processing
    conclusions remain protocol proof obligations, as do source/time authentication, closure to prior processing
    (or own acceptance) and the store-to-seen/no-suppressed-release joins.
  - No FIFO channel, retry queue or separate full-ancestry envelope is assumed.
- **Release at the delivery's own time.** What a delivery makes a node emit, relay or acknowledge leaves at the
  delivery's time. A protocol has `deliverDuties : Time → List Duty` (default `[]`; a skeleton lists them as
  `deliverOrder`), and `Run.step` at `.deliver v o t` runs them on the processed node and then the gossip
  `releaseAll`, as an awake tick does; `releases v o t` holds at the delivery's time through `Run.SendsAt`, and
  `Unforgeable`'s earlier send may be a delivery.
  - Reason: the protocol texts read an admission or a vote cast at a receipt as an instantaneous send ("the network
    relays each accepted object"; relay uses the acceptance time, also for an asleep receiver), the claims' proofs
    A1.2/C1.1 (`writer_pool`), A1.3 (`fastLock_same_slot`), A1.7 and the Sleepy invariant rely on it, and model
    runs showed that release at the next awake tick, or even one unit late, breaks R.1/S1 under a sleeping
    admitter, while delivery-time release had no violation. Persistence across sleep alone is not enough.
  - Rejected: weakening `SyncOn`/`SyncAC` to the sender's first awake time (the proofs cannot absorb it), a
    gossip-only release at deliveries (a vote cast at a receipt would still wait), and votes carrying their head
    block (a spec change for an engine defect).
  - The Goldilocks skeleton's delivery duty is one `.poll`, a drain: `fgDue` is false at every cut (set only by the
    tick's `pollPropose`), so a delivery emits at most the queued vote and the relay gossip, and
    `signed_only_in_ticks` stands.
  - `CommLog.EagerFrom.recv` is strict (`max t g < a`): the canonical schedule fixes the deliveries at `a` before
    the delivery-time releases at `a` exist, so those are served from `a + 1`. Every regime premise the witness runs
    serve (`PSync`, `SyncUntil`, `OutageNet`) is still implied (`EagerFrom.psync`).
- **Received payload objects are processed in preorder, except those of a refused block.** A delivery traverses
  the object closure, processing a canonical block before its carried attestations. Wrappers have no
  canonical node event, and nested wrappers do not hide their contents. A block that the node drops as of a future
  slot, or that the FG refuses, gets no handler for what it carries, and neither does a block-shaped object (a
  header item) that fails the wire checks (composition.tex §"Blocks": the check drops it with no effect); a later
  delivery can carry those objects again. Processing them anyway would only let the adversary reach a node through
  blocks it does not accept. Only a newly accepted block is relayed: a receipt of a block the node already holds is
  refused by the FG and is not forwarded (composition.tex §"Model"). A vote is forwarded, in a signed envelope
  stamped with its admission time, exactly when a call other than a restart newly inserts it into the pool; the
  restart forwards nothing (`SendOrAdmit`). A vote the restart drops is
  forwarded again when it is re-admitted, as a fresh admission. The attestations of an accepted block get actual
  attestation calls; its declared head votes are not objects and get no call. Block-before-payload preserves the block handler's
  priority (including any vote it emits); the later message handlers use the resulting state. The one-vote
  invariant applies to arbitrary same-time object lists, so one delivery poll still drains the emitted vote.
- **Finite observation coverage is separate from labelled action coverage.** `Trace.observationHorizon` defaults to
  `none` (the action-only horizon); `InHorizon` also admits a cut reaching a time covered by explicit finite
  metadata. Canonical traces set the engine horizon, clamp wakefulness to `[0, horizon]`, and stutter unlabelled at
  `horizon + 1`. Reason: action-only coverage could never supply the strictly later cut that `ready_read_cut_at`
  requires (a valid one-validator, `Δ = 2`, horizon-1 witness shows it). No engine premise, readiness condition,
  handler call, signing or duty is added; canonical labelled cuts stay bounded by the engine horizon,
  `SimulatesAt.covered` still covers actions only, and both component projections preserve observation metadata.
  Unlabelled padding alone is not a readiness repair.
- **Pre-outage synchrony cuts off recipient deadlines, not send times.** `SyncBefore` requires block delivery
  only when the recipient's protocol deadline, including its latest wake, is at most `b₀`. Pre-outage synchrony
  uses it instead of `SyncRun 0 (b₀ − Δ)`, which imposed obligations after arbitrary later wakes inside the
  outage. The cutoff is conservatively the protocol deadline itself: deadline `b₀` is covered, `b₀ + 1` is not.
  The strict processing bound and the send-time lower bound are kept. `SyncBefore` states block delivery only.

## Adversary growth

- **Faults grow by identity.** The single source of truth is a monotone set `faultyAt t` of compromised
  validators (L0 `EnvPoint`, L1 `Run`). Counts are derived. A non-decreasing count alone would admit a mobile
  adversary that keeps every extracted key while the count stays small. Every honesty test reads the time of its
  event: a validator in `faultyAt t` is faulty for every event stamped `t`. A constant set is the static adversary.
- **Ordinary keys, immediate compromise.** From its compromise on, the adversary holds the validator's signing key.
  It can sign objects that claim an earlier slot or role, since the claimed slot is not the signing time.
  `Unforgeable` binds a signer honest at the delivery time, and `Credentials` binds every key, compromised or not.
  No forward security and no corruption delay are modelled. A delay would need corruption requests as well as
  effective compromise, and it does not stop old-key forgery once the key is extracted.
- **Forward-secure vote keys (untrusted extension).** `Growing.ForwardSecureVotes` (`Results/Spec/ForwardSecure`)
  restricts runs: a slot-`s` vote whose validator is honest at the earlier of its receipt and `t_s + Δ` was emitted
  by that validator by `t_s + Δ`. The bound on the emission matters: after its compromise a node's cuts follow no
  law, so an emission at any earlier cut could be the adversary's own. `t_s + Δ` is the last time an honest node votes in slot `s` (`goldilocks-spec.tex` §"When the
  node votes"), so honest code never needs the key later (`HonestVotesByDeadline`). The law reads the slot a vote
  claims, not a signing role: at the model level the stock vote binding signs votes in `.poll`, which has no slot,
  so a model-level form needs a committee binding. Blocks and attestations keep ordinary keys; FG attestations carry
  no slot or time. Its first consumer is optimistic inclusion, whose count at `t_p + 2Δ` exists only against
  backdated second votes (`OptimisticInclusionForwardSecure`). The Spec and the certified statements keep ordinary
  keys.
  In the execution model the same restriction is `Model.Run.ForwardUnforgeable` (`Results/Spec/ForwardSecureModel`),
  read on the role an object is signed in: the committee vote role of slot `s` has deadline `t_s + ΔAC`, the
  proposer and poll roles have none. The deadline is a public number per role, not a protocol predicate, and it is
  held to honest behaviour by `Model.Run.SignsByDeadline`: a deadline earlier than honest signing would restrict the
  adversary below any deployment. At the population vote binding votes are signed in the poll role, which carries
  no slot, so the model-level statements are made at committee bindings.
- **Charging at consumption.** An honest signature made at `t` and consumed at `d` could be counted twice if its
  signer were compromised in between and signed a conflicting object. Every participation budget is therefore the
  static count on the view retained through the consumption horizon (`EnvPoint.retain`, `lookAhead`): support at
  `t` counts only validators still honest then, against the faults of then. The windows are contract numbers.
  Larger windows are stronger premises, and `Params.Admissible` leaves them unbounded, like `catchUp`.
- **Scopes.** A read made while honest stays protected after its reader is compromised: reader predicates are
  evaluated at each cut's time. A release, or a transaction submitted to a node honest and awake at the
  submission, stays owed by the network after its sender or recipient is compromised (persistent network
  ingress). Without that, a transaction whose only recipient is compromised before dissemination could never be
  served. A recipient is served while it is honest through the deadline. Non-framing protects a validator honest
  at `d` against the evidence nodes saw while honest by `d`. Past honesty does not prevent later conviction,
  because an extracted key can sign a conflicting object.
- **Goldilocks windows.** These numbers are the windows of the growing-fault proofs' counts, read off the
  constant-fault proofs' window audit. None is a service constant:
  - sleepy look-ahead `5`: support at the participation point `t_s + Δ` of a slot's votes is last counted by the
    slot's confirmation update at `t_s + 6Δ`, whose pool admits equivocating second votes;
  - outage population and committee look-aheads `5`: at each observation time `t`, support is honest through
    `min (t + 5Δ) horizon`. The committee may have been selected earlier in the look-back; its charge is still
    relative to `t`, so population and committee counts use the same retained view;
  - proposer hold `1`: a proposer compromised before the slot's votes are cast can split them with a smaller-root
    second proposal (fork choice breaks score ties by the smaller root), and all votes are cast by the tick at
    `t_s + Δ`.
  The healthy budget needs no window: it is the bound at the horizon, and claims through a time `b` need only the
  faults by `b` (prefix closure). `ΔFG` enters no window. Increasing a window, or adding a premise, after the
  statements land is a statement correction, raised with a counterexample.
- **The static adversary keeps full strength.** `ShapeObligationsOn`, `CorrectProtocolOn` and
  `Review.ObligationsSufficientOn` state the obligations and correctness on a class of runs. At constant faults
  they are the static statements, so negative tests are also stated there. The growing-fault statements are
  additional. Challenge certifies the Goldilocks endpoint and headline under growing faults (`MeetsObligations`,
  `GoldilocksCorrect`, `Statements/Obligations`), proved by `Instances/Goldilocks/Proofs/Growing/Obligations`.
  Each growing-fault milestone is a milestone of its own, `Instances/Goldilocks/Proofs/Growing/<M>`, entered
  through its `Main`.
- **Continuation is not part of correctness.** A hand-over after healing is a separate side property:
  `Continues` (`Instances/Goldilocks/Milestones/Spec/Continuation`, generic over `System`), stated for Goldilocks
  as `GoldilocksContinues` (`Instances/Goldilocks/Milestones/Statements/Continuation`). A run healthy from GST up
  to a hand-over time at or after the heal point is only sleepy afterwards, its corruption growing from below `β·n`
  to `⌊(n − 1)/2⌋`, with fewer than `α·n` convicted by any two honest views (the generic form of the slashable
  bound of `AvailableChain.FGSA.Run.WeakContinuationGrowthClaim`, archived at `79cdddc8`); its available and stable
  outputs stay safe and live. It is a single run with growing faults, which covers that claim's two runs (a source
  prefix and every retained-set continuation of it); no seed is fixed, because the claims are the generic
  ready-reader safety and transaction liveness. It is an untrusted milestone statement: not trusted, not in the
  spec snapshots, not reached by Challenge, and not part of `CorrectProtocol` or `GoldilocksCorrect`. It is
  proved from `GoldilocksCorrect` (`goldilocks_continues`, `Instances/Goldilocks/Proofs/Growing/Continuation`):
  past the horizon the hand-over is the healthy regime; before it, the healthy prefix through `T` seeds a
  sleepy invariant on the chain healed by `T`, whose reads give safety from the heal point and whose
  inclusion gives liveness for the deadlines after `T`.

## Contract numbers

- **Assumptions are minimal, guarantees may be loose.** Loose numbers are acceptable for the latency, healing-time
  and catch-up guarantees, never as a reason to strengthen an assumption. Progress recurrence is as weak as the
  proofs allow (no consecutive honest proposers), and the same premise-minimisation rule applies to every contract
  assumption. Generic correctness admits non-optimal fractions; Goldilocks pins the optimal ⅓ and ½.
- **Correctness and optimality are separate.** `Admissible` requires `0 ≤ θ < 1`, positive β and βK,
  and `β ≤ α ≤ 1`, with positive catch-up and budget. It neither orders β and βK nor caps βK at ½.
  `OptimalFaultTolerance` pins `θ = ½`, `β = ⅓`, `βK = ½`, leaving α unpinned; one θ governs both
  population and committee participation. The unused cover fraction is absent. `GoldilocksCorrect`
  conjoins correctness with optimality; generic correctness does not assume optimality.
- **Realizability follows the fractions.** `Params.Room` requires `θ·n < n − 2`,
  `1 < β·(n − 1)` and `1 < βK·(n − 1)`, over rationals. Admissibility permits such a population,
  so the realizability guard is not vacuous. Stress quantifies over every `k ≥ 2` with `θ·(k + 1) < k`,
  before choosing its index and delays; the two-node minimum retains distinct-node liveness activity.
  At the optimal fractions these are exactly the former population minimum five and awake bound two.
- **Fixed assumptions, then guarantees.** `ContractAssumptions` is fixed before any coefficient is chosen and is
  independent of the outer gap `X`; the coefficients (`contract_coefficients`) are closed formulas in `k`, `δ_t`,
  `fgSlots` and `X`. The outage lag, budget, look-back and recovery delay are fixed numbers, not guarantees.
- **No ratio on the review surface.** `ContractAssumptions` takes the FG delay in slots, `fgSlots ≥ 2`, with the
  timeout `3·fgSlots ≤ δ_t`; the contract sets `fgDelay := 4·fgSlots − 6`, so healthy runs have
  `6·ΔAC + ΔFG ≤ 4·fgSlots·ΔAC` (the paper's `c_F ≤ fgSlots`).
- **All time numbers are `ΔAC`-coefficients**, the node and the engine delay alike (`Δ_p = Δ_e` under half-open
  delivery). Current values:
  - catch-up `19` (`contract_catchUp`): it covers the Sleepy margin, `18ΔAC + 1 ≤ 19ΔAC` for every `ΔAC ≥ 1`. It is
    flat, not `k`-dependent. Outage participation has a separate, longer catch-up; readers keep this one.
  - latency `4X + 6` for available and stable (independent of `fgSlots`), `4(X + 3·fgSlots) + 1` for final: the
    final latency covers the window of span `3·fgSlots` (`finalWindow`) and one delay. The post-heal proofs do not
    consume the row-timing components of their premise bundles, which is why the nonfinal latency does not read
    `fgSlots`; this is not a theorem that removes all row assumptions.
  - heal `catchUp + M_f` (`contract_heal`), with `M_f = healMargin = 16 L_drain + 8k + 28δ_t + 28X + 56 + 5G` and
    `L_drain = 2k + X` (expanded `40k + 28δ_t + 44X + 56 + 5G`; heal `367` at `k = 2, X = 1, δ_t = 6, G = 0`). It is the final
    route's heal bound on the key-dependent rise-round route at `λ = 2Δ` (the closed-form reset bound
    `ready + healthyResetCoeff·Δ + 5(d + GΔ)`, using `final_reset_bounds_within` at effective latency
    `d + GΔ`, which covers the four-attempt bound
    `(16 L_drain + 24(δ_t + X − 1) + 52)Δ + 4(d + GΔ)` of `Generic.exists_reset_within`, where `d`
    is the raw vote latency; the nonfinal route pays `4GΔ` on both sides. The test
    `Obligations.Test.Contract.heal_val` checks the identity
    `(16 L_drain + 8k + 28δ_t + 28X + 46)·Δ + 5λ + 5GΔ − 2 = healMargin·Δ − 2`),
    which gives a lower heal than the earlier five-window frame route; the untrusted reset coefficient
    `healthyResetCoeff = 16 L_drain + 24(δ_t + X) + 40` moves with it, and
    `M_f` also covers the nonfinal reset reserve for `δ_t ≥ 6` (`healMargin_ge_reset`, slack `4δ_t − 13 + 5G`). A
    smaller heal makes `healthyLive` and `healedSafe` hold from earlier and shortens `healedSafe`'s progress window,
    so both get stronger; `Admissible` does not bound the heal, and the generic realizability witnesses give
    `SafeActive` from every start, so realizability is unaffected.
  - arming lag `4k + 6`: the label before the outage label (`k + 1½` slots before `b₀`) is fully armed by `b₀`.
  - look-back `η = 12k + 7`: the proof window `[b₀ − (4k + 6)ΔAC, b₁ + (4k + 6)ΔAC]` starts by
    `t_{j₀ − k}` (the formation window of the arming lock) and ends after the restored votes of labels up to
    `j₀ + k`. Its length is at most `(budget + 2(4k + 6))ΔAC = (12k + 7)ΔAC`; clamping only shortens it.
  - outage participation catch-up `max cDur (η·ΔAC − 1)`: `Ready c` requires awake time throughout
    `[max 0 (t − c − 1), t]`, so readiness covers the full look-back. The `1` is one time unit, not one delay.
    At the endpoint this catch-up is `(12k + 7)ΔAC − 1`, while readers and the other regimes keep `19ΔAC`.
  - recovery delay `9`: enough for the restored votes of the locked validators to bring the confirmed read back
    above the record.
  - outage budget `4k − 5`: the bound of the obligations proof. The lock window keeps an unpolluted label for gaps
    up to `(4k − 5)Δ` (`exists_unpolluted_label`), and the restored label stays within `j₀ + k`
    (`stop ≤ t_{j₀+k} + Δ`, one tick of slack, pure time arithmetic). A larger budget weakens `OutageTimes`, so
    `persists` is stronger; no other row reads it, and `budget_pos` holds (`4k − 5 ≥ 3`). `4k − 4` would break the
    restored-label bound: at `k = 2`, `Δ = 2`, start `11` (`j₀ = 0`) the bound is `18`; `4k − 5` gives stop `≤ 17`
    and `4k − 4` gives `19 > 18`. The earlier `4k − 6` came from the node-level phase-sensitive outage condition
    (V), which went with the node-level regime rows.
  - committee look-back `η·ΔAC`: the participation bound at `t` holds in every nonempty committee selected
    at `s ∈ [max 0 (t − η·ΔAC), t]`. This supplies the proof's slot committees at a common observation time,
    with a common ready set and fault charge. Reusing `η` avoids another parameter; `(8k + 3)ΔAC` suffices
    to cover the proof's committee selection times, but is not used as a separate bound.
  - committee look-ahead `5` (`committeeAhead`): a slot committee's support at `t_s + ΔAC` is charged with the
    faults up to the slot's confirmation update at `t_s + 6ΔAC`, as for the sleepy look-ahead. The outage
    clause uses this same look-ahead relative to the observation time, not the earlier selection time.
    Each look-ahead is set from its own consumer, with no general rule between them.
- **Catch-up is a guarantee coefficient, but its effect is mixed.** A smaller catch-up makes more validators ready
  (shorter `cDur`), which weakens the sleepy and outage participation premises, but it also starts the healthy
  progress window (`healthyLive`, `healedSafe`, `prog [ready, …]`) earlier, so a catch-up change can make those
  rows incomparable with the former ones. The outage participation catch-up is the maximum of `cDur` and
  `η·ΔAC − 1`, so reducing `cDur` below the latter does not change outage participation.
- **Deep FG sources share one outer gap (scope S1).** With deep sources on
  (`Setup.deepDepth = some D`), the heal-time argument needs `11 + healMargin(X) ≤ 4D`: no deep source at a height
  above `H_z` is old enough before the heal. The contract admits only those gaps (`DeepAdmits`, the index
  `{X : ℕ+ // DeepAdmits S A X}`), and one shared `X` indexes every row, because `Contract` has a single `Idx` that
  every row family quantifies over, and `ProgressReq` has no conjunction to carry a per-family bound. Splitting the
  rows needs a second headline conjunct in the instance statements (S2) or a per-family index filter in the core
  `Contract` (S3). The cost: under `some D` the sleepy, healthy and healed-safety rows, and the continuation
  rows of `GoldilocksContinues` (stated at the same headline contract), all lose the gaps
  `X > xMax(D) = ⌊(4D − 315)/44⌋` at `k = 2`, `δ_t = 6`, `G = 0` (`D = 300` keeps `X ≤ 20`), although the paper
  sketch gives Sleepy safety and liveness under the live-lock anchor with no gap bound. S2 or S3 is the upgrade path;
  proving the healthy rows for every `X` (S4) would remove the restriction. At `deepDepth = none` every gap is
  admitted (`deep_final` is vacuous), up to the reindexing `{X // DeepAdmits S A X} ≃ ℕ+`. The depth must admit the
  final pattern's tolerance gap `3·finalSlots + 2` (`deep_final`; `ProgressTolerant` needs `span + 2 ≤ gap` for every
  provided capability), so `4D ≥ 40k + 28δ_t + 132·finalSlots + 155 + 5G`: at stock numbers `D ≥ 167`, where
  `X ≤ 8` (`xMax(167) = 8`, exactly the final pattern's gap). S2 keeps this bound, since `ProgressTolerant` is
  checked at the restricted headline contract; S3 would keep the stock least depth at `D ≥ 90` (gap `1` admitted),
  since its tolerance witness comes from the unrestricted index while the healthy rows read only admitted gaps.
  At stock numbers (`k = 2`, `δ_t = 6`, `finalSlots = 2`, `G = 0`) the bound is `667 ≤ 4D`, and the least such
  depth is `D = 167` (`4D = 668`). Every claim at the headline contract, `GoldilocksContinues` included, holds
  only for assumption sets `A` that satisfy `deep_final` (a field of `ContractAssumptions`) and at admitted gaps.
- **Deep FG sources: a reset budget in the generic healing contract.** A deep
  candidate of state height above `H_z` is excluded only until the end `c_z + 4DΔ` of the deep quarantine, after
  which a high source need not be a fast lock. `ACHealing` carries an abstract `ResetAdmissible : Time → Time → Prop`
  (default `fun _ _ => True`); `heal_after_reset`, `HealthyReadPoint.healed`, `HealthyReadPoint.proposal` and
  `ResetHealBudgetSupply` take or provide this predicate at the same reset. `GoldilocksHealingData` pins the
  Goldilocks supplier by `O.ResetAdmissible = ResetInBudget sp.toParams sp.deepDepth O.drain`. `ResetInBudget`
  stays in Generic: the slot after the reset's drain is at most the given depth in slots after `c_z`;
  with `sp.deepDepth = none` the bound is vacuous.
  Origin and compatibility arguments stay in the concrete Goldilocks proof, not in the generic reset contract.

## Regimes

- **The generic outage has run-wide η-sleepy participation and no always-awake participation premise.**
  `System.Outage` has exactly four clauses: `OutageTimes`, `OutageNet`, population η-sleepy participation, and
  η-sleepy participation inside every nonempty committee selected in the look-back. Both participation clauses hold
  at every `t ∈ [0, horizon]` with catch-up `max cDur (η·ΔAC − 1)`. Selection times are clamped to `0`: the
  shifted selection reads `max 0 (t − δ)`, never a pre-run time. Validators may sleep and wake; those awake
  somewhere in the look-back but not ready count against its participation bound. This supplies a continuously
  awake support set without requiring every honest participant to stay awake. `CorrectProtocol.persists` still
  protects every reader ready with `cDur` from `b₁ + recovery·Δ` (`ProtectedReadyFrom`).
- **The Goldilocks outage regime uses `η = 12k + 7` and `θ = ½`.** The look-back covers the proof window and
  the participation catch-up makes its ready validators awake throughout that window (§"Contract numbers").
  Both look-aheads are `5`, so the population and committee inequalities use one retained view. At `η = 0`,
  the generic participation clauses reduce to plain sleepy with `cDur`; `Params.standard` keeps that default.
- **Outage participation is η-sleepy, without an always-awake set.** Honest validators may fall asleep inside
  the proof window; instead, the θ-fraction participation bound over the look-back holds at every run time, in
  the population and in every nonempty committee selected in the look-back (a majority at the Goldilocks
  `θ = ½`). Increasing `η` strengthens this participation premise.
- **Sleepy and Outage carry no ratio** (§"Network and delivery"); only Healthy bounds `ΔFG`.
- **Committee clause of the outage regime.** `System.Outage` also reads the external selection
  (`External.selected`: in the model, the actual selection of the protocol's public `participationRole` at the
  observation slot, the whole population when it has none). Its look-back committee clause asks η-sleepy
  participation, at every run time `t`, inside each nonempty committee selected at `max 0 (t − δ)` for
  `δ ∈ [0, η·ΔAC]`, with the outage catch-up and its own look-ahead `committeeAhead·ΔAC`. Reasons: a committee
  protocol counts its votes inside the slot's committee, so its outage argument needs the participation bound there,
  not only in the population; quantifying over the look-back reaches every committee the proof counts at one
  common observation time, with one ready set and fault charge, and no run-dependent band; a committee is the one
  selected for its observation slot, and a later fault charge reads that same set rather than selecting again.
  The clause is vacuous at empty selections; at a population-wide selection with `committeeAhead ≤ ahead` it
  follows from the population clause, so a protocol without a participation role meets exactly the population
  regime at such numbers.
- **Committee clauses of the sleepy and healthy regimes.** Sleepy retains its population participation condition
  and adds the same condition inside selected committees, without look-back and with the committee look-ahead.
  Healthy retains the population fault fraction β and uses the contract fraction βK for each nonempty committee
  selected from GST onward, charging faults at the horizon. Correctness statements are parameterized; instances
  supply their concrete fractions. Full-selection healthy equivalence takes β ≤ βK explicitly:
  it makes the population bound imply the committee bound at full selection, but is not an admissibility
  restriction. The standard and Goldilocks values β = ⅓ and βK = ½ satisfy it. The healthy generic
  reductions separately require `HealthyBetaFit` (β ≤ ⅓) and `CommitteeHalfFit` (βK ≤ ½), discharged
  by the instance. Population thresholds serve population claims; committee bounds serve committee-counted claims.
- **Node-level regime rows.** The node-level rows R.1, R.2, R.7 and R.8 (`Milestones/Statements/Regimes/{Sleepy,
  Always}`) are proved milestones, and the obligations proof uses their definitions. The node-level rows R.3–R.6
  (healed, final, outage, weak continuation) are not stated: R.3–R.5 correspond to the generic rows `healedSafe`,
  `healthyLive` (through `ShapeObligations.correct`) and `persists` of `MeetsObligations`, and R.6 (weak
  continuation) has no generic row. None of them was proved or reached by Challenge, Solution or the endpoint.
- **No cross-node nesting statement.** Cross-node compatibility follows from healed safety plus R.8's
  `OutputsNested`: a finalized read is below its node's confirmed read, which is compatible with the other ready
  confirmed read. The same-instant ancestry is false (a carrier-delay replay shows it), and a lagged ancestry is not
  stated. This does not change R.8's local nesting.

## Goldilocks model choices

### The node as a chain shape

- **The Goldilocks node as a generic shape, simulated rather than equated** (`AsChainShape`). The wire format and
  digest are the refinement's choices, not the spec's:
  - `n`-independent bodies (the family needs one body type for every parameter set; a fixed-`n` body was rejected);
  - canonical signed objects (a block's header carries the canonical objects of its payload, so the engine's view
    contains the evidence G1.5 needs);
  - a digest from the engine's hash with the genesis root as a parameter (a header naming genesis by digest is
    dropped, so `RootOk` holds by construction).
- **Step order** `[poll, poll, pollPropose, propose, poll, poll]`. The node's tick is the poll proposal step at the
  public times (a duty, so it runs only awake; putting it in `clock` was rejected since `clock` runs asleep). Two
  leading polls release the bodies queued since the last tick, so that a proposal carries only released objects
  (filtering own objects out of the proposal was rejected; a held own attestation needs no filter either, since it
  is not in the pool, see the late-release entry below); the trailing polls run the FG update and drain the tick's
  vote and attestation.
- **State.** The family's state is a Goldilocks state at every proof of `1 ≤ n` (`PubState`; a `dite`/cast family
  was rejected).
- **Simulation.** `SimulatesAt` maps engine cuts to node cuts with a monotone `ι` and relates ticks, deliveries
  (`DeliverSeq`, one group per canonical object), restarts and releases; releases and relays are related at the
  delivery time (`ReleasedFrom`, `RelayedFrom`). The proposer is the run's selection (`runProposer`), and
  `selValid_proposer` (`ConsensusLeanTest/Goldilocks/Refinement/Simulation.lean`) derives the proposer equation
  from `SelValid`, so engine-level Goldilocks theorems carry no proposer-selection hypothesis.
- **The spec block carries the engine's input.** The engine hashes the whole header `(parent, pos, input, info)`
  and `compile` writes `input := encodeTxs mempool` outside the shape's `Info`, so two engine blocks differing only
  in `input` have different hashes; without the field they would have one spec content, `RootOk` with one digest
  could not hold of both, and the refinement could not be stated faithfully. So `Common.Block` has a field
  `input : Nat`, the digest is over `(parent, slot, input, FG payload, AC payload)`, and the node's tick event
  carries the input (`Node.Event.tick x`; `mkBlock` writes it; the AC never reads it). Rejected: the input through
  the AC payload via `ACInterface.proposal`, which changes the generic AC interface, the AC payload pair and every
  proved AC file; the field leaves the AC and FG-store lemmas (generic in the block type) intact. The spec folds the
  input into the AC payload (`specs/goldilocks/tex/shared/composition.tex`: the AC fixes the encoding of its
  payload); the mapping records the field as that encoding.
- **The proposer schedule is not runtime data.** The runtime `Params` and `FGParams` have no proposer schedule:
  once receiver credential checking belongs to execution validity, `Store`, `NodeState` and `ACInterface` need not
  know the selected identity. The schedule is passed separately to node tick/proposal semantics and to the
  statements that refer to the slot proposer; the simulation supplies it from the run's selection. Genesis uses a
  fixed validator index, not the slot-zero proposer. Reason: no repeated state transports and no arbitrary schedule
  hidden in runtime data. The engine's `dutyStep` gates both state mutation and release on selection.
  Delivered-block proposer correspondence is an explicit `LocalRun.proposerCredential` obligation, including
  faulty signers, proved for the canonical simulation by `simTrace_proposerCredential` (`Lemmas/Simulation/RunSchedule`).
- **Restart is an order-free bulk stamp.** A restart keeps locks, `latestConfirmed` and `mayVote`,
  resets the remaining fields, sets `restartTime` to its time, and stamps genesis `⊥`, other
  roots in the frame `ETime.of t`, and outside roots `⊤`. It emits nothing and admits no votes.
  No replay order is a protocol parameter: stamping observes no enumeration, including on raw inputs.
  Forgetting an order from a setup has a section for every validator count, including zero:
  classically choose a parent-order enumeration when one exists, and otherwise use the empty list.
  This construction uses only the validator count and genesis root, not runtime parameters or a
  positive-validator hypothesis. The projection and section are not an isomorphism of setup types.
  Restart preserves stored lock expiries; it does not recalculate them from the restart time.
- **The publisher.** Successful block cuts, including own-proposal acceptance, enqueue signed timestamped wrappers;
  duplicate or refused calls do not. A durable node-root-to-wrapper map supplies the exact same-origin parent; the
  next selected poll drains the event queue in acceptance order through `releaseAll`, after the vote/attestation
  polling. A missing non-genesis parent produces no candidate, and a reachable-state invariant must exclude that
  case. Candidate construction is not successful publication: the publication contracts need their own
  prefix-guard and provenance proofs, and release analyses must account for the forwarding releases and their
  additions to `seen`.
- **Late release of signed FG attestations.** A validator may sign an FG attestation and publish it later, on a
  per-validator release schedule (`Setup.release`), with a release gap `R` in the contract next to the signing gap
  `G`. Choices:
  - *The own attestation is admitted at release.* `fg_attest` and the record `Λ` change at the
    signing tick. The node's own `on_attestation`, which admits the attestation to its pool, runs at the signing
    when the schedule allows release then, and otherwise when it publishes its held attestations, before that
    time's later FG update. So a held attestation is in the record but not in the pool, and the proposal carries
    every eligible attestation of the pool (`proposal_attestations`) with no filter; the tick event is
    `Node.Event.tick x fgDue`. Rejected: admitting the own attestation at the signing and filtering held
    attestations out of the own proposal (the filter needs a list of held attestations on the tick event, an omission law in
    the run model and a kept-rows premise in the healing statements); a contract premise that every slot start
    allows release (it restricts every schedule); publishing held attestations inside the block (it would deliver
    them within `ΔAC` and undo the hold).
  - *The pool is in admission order.* An own attestation enters the pool at its release, after attestations of
    other validators admitted meanwhile, so the pool order can differ from signing order and from publication
    order. Nothing reads the pool order beyond `proposal_attestations` keeping it.
  - *`R = 0` is a relation, not an equality.* With the schedule that always releases nothing is ever held, and a
    tick admits to the pool only the attestation its FG update signs (`admitsAt_tick_of_release`, `⊆`), exactly
    that attestation when it is new to the pool (`admitsAt_tick_of_release_eq`, `=`; for a tick whose group signs
    `a`, `admitsAt_tick_of_signing`). On a valid run the condition always holds: an own attestation enters the
    pool at its release, so one in a node's pool was signed by the node earlier (`pool_own_signAt`), and a node signs
    an attestation once, so the attestation a tick actually signs is not yet in its pool (`fgSigned_not_mem_pool`).
    A tick therefore admits exactly the attestation its FG update signs, with no filter on the pool
    (`admitsAt_tick_of_release_signed`). In the canonical trace that admission is its own
    `.attestation` group right after the tick group of the same engine event (`pool_release_zero_relation_tick`),
    and a tick that signs nothing new has only its tick group (`pool_release_zero_relation_tick_none`). So the run
    at `R = 0` relates to the run without a release schedule by this placement of the own admission; it is not the
    same run.
    The lemmas cited in this bullet were unused and are deleted; the relation is no longer stated in Lean.
  - *Own publications are exempt from the cross-validator phase order.* The three phase-order clauses
    (`Node.LocalRun.phase_order`, `Growing.LocalRun.phase_order`, `RunOrder.phase`) order two groups of one time
    by phase unless the earlier one is another node's own publication (`RunTrace.OwnPublicationAt`). So the trace
    emits a node's own admissions right after its own tick, where the engine has them, and the engine state agrees
    with the trace state at every cut. `OwnPublicationAt` is structural: an `.attestation` group with the node's
    own signer field that adds a new pool entry, in a contiguous tail of such groups of that node right after its
    tick. On an arbitrary run trace it does not certify that the attestation came from the node's own release
    rather than a wire receipt, and no such converse is claimed. The canonical trace's phase-order proof
    (`Lemmas/Simulation/NodeRunSchedule`) is narrower: it locates each group in its engine event and uses the
    engine's event order to isolate the actual tick-admission tail, which it then shows is an own publication; a
    wire delivery cannot produce the exempted inversion there, and order within one node is kept unconditionally.
    Rejected: emitting the admissions after the time's last tick, which needed either a premise on
    `RunMap.state_eq` ("the cut is not inside a tick phase after the node's own tick"), an artifact of the trace
    layout, or a representative-cut index on `RunMap` (`repIdx`; it loses the joint-state equality of the nodes at
    one engine cut).
  - *A separate queue.* Held attestations wait in `held`, never in the vote outbox, so a held attestation never
    delays an AC vote. AC votes are never held: the sleepy and confirmation arguments count honest votes by their
    deadlines.
  - *Release all at once.* The first selected poll after the tick step of a time at which the node is awake and the
    schedule allows release publishes every held attestation, oldest first, at the end of its batch. Moving them
    into the outbox (one body per poll) was rejected: a backlog could push a release past the gap bound.
  - *Contract form.* `R` is charged like `G`: the final anchor spacing becomes `⌈(6 + F + R + G)/4⌉` and the FG
    delay bound `F` is unchanged. Rejected: folding `R` into the FG delay bound (it narrows the networks the
    contract covers and is never tighter), and merging `R` into `G` (it would charge the heal margin for waits
    that delay no report).
  - *Proofs.* A held attestation is extra FG delay `RΔ`. L0 delivers only from a sender honest at release, so the
    run-level delivery premise under growing faults asks the signer to be honest when its release falls due, for
    its own signing and the self-admission that follows it, and for no other admission. The release gap enters
    the proofs only through `Obligations.releaseGapAt_of_assumptions` (`release_liveness`), so the supplier run data
    (`GoldilocksRunData`) carries no release conjunct.
- **Collision transport targets the constructed trace.** It targets the canonical trace constructed from the
  engine run, not every simulation witness: simulation coverage alone does not identify all block calls with
  engine objects. Tagged genesis roots make freshness unconditional, so neither transport nor finalized
  accountability assumes it.

### Protocol rules

- **Proposal construction is read-only.** `acProposal` unlocks a working copy for the parent
  walk and anchor, then returns the original state. The proposer processes its block through the
  ordinary `onBlock` handler from that unchanged prestate; that handler's vote uses its own
  frame and merged view. The generic interface requires the parent to extend `F`, not to
  equal the served head of the returned state. Requirement ids 1–3 and 5 are kept; there is no
  requirement 4. The virtually unlocked head equality is Goldilocks-specific.
- **Graded fast locks.** Each lock carries its own expiry, fixed at the write; a lock is live at `t` while
  `slot(t) ≤ l.expiry` (`Lock.LiveAt`); unlock and the move back keep it, and a restart keeps the locks. A slow lock
  of slot `s` gets `s + k`. A fast lock of slot `s` gets `fastExpiry`, `min(s + k, E + c)`, with `E` the
  latest expiry of the node's live fast locks of earlier slots; it gets `min(s + k, s + c)` when no live fast lock of an
  earlier slot remains (a gap in fast confirmations shortens it only once those locks have expired). There is no inner
  `max(s + 2, …)`: on a lawful run every lock of `E` is live and `c ≥ 2`, so `E + c ≥ s + 2` already, given the `LocksWF`
  cap and a legal write slot (`s ≤ slot t`); raw inputs with uncapped expiries or `s > slot t` can give less.
  `c ≥ 2` is a parameter (`ACParams.c`, `Setup.c`, no `c ≤ k`) that no coefficient reads. The cap is at the write; "a live lock
  is recent" comes from the run invariant `l.slot + 2 ≤ l.expiry ≤ l.slot + k` (`LocksWF`). The rule's four
  choices:
  - **per-slot `E`**: `E` counts only fast locks of earlier slots (`l.slot < s`). Without it, repeated optimistic
    writes within one slot ratchet the expiry up to the cap; with it, the deadline grows by `c` per slot.
  - **`E` is not filtered by branch**: it is the node's local fast-lock history, not support for the branch, so a
    fast lock unlocked or moved back to `Φ.F` still feeds `E`, as do optimistic locks on genesis or on a common
    prefix. Such a lock vetoes nothing, and no proof reads `E` beyond the bounds `[s + 2, s + k]`, so a filter would
    add text and buy nothing.
  - **independent fast and slow writes**: over the path, the deepest fast block gets a fast lock with
    `fastExpiry` and the deepest slow block a slow lock with `s + k`, each written when it exists. The earlier form
    (a slow-qualified update's fast lock getting `s + k`, "keep the highest deadline") was dropped: the spec loses
    `lockBlock`, its conditional and the `≠ D` clause, and `SlowLockAt` loses two clauses. The outage arming uses
    the slow lock, and no statement needs the deeper fast block to live more than two slots.
  - **the veto stops only the record**: a result that conflicts with a live lock leaves `latest_confirmed`
    unchanged, but the locks are still written, over the blocks of the result's path that conflict with no live
    lock. This closes the veto branch of the outage cover base, and an unvetoed update behaves exactly as before
    (the filter is vacuous). The fast write is kept as well (over a slow-only alternative). Its pre-GST effects
    are bounded, pre-GST only, and leave `MeetsObligations` untouched: (i) the fast write is an FG source, so a
    vetoed node may lose a finality bit; this is not veto-specific, since an unvetoed node with the same pool, no
    lock and no FG view of the later block fast-locks the same ancestor and loses the same bit, while a node that
    already holds that block normalizes the lock to a compatible viable ancestor and does not; (ii) a vetoed slow
    lock may pin the node up to `k − 1` slots beyond the vetoing lock's expiry.

  `fastSelect` stays the raw test, so A1.4 (b) (`OptimisticNextUpdate`) keeps its meaning. `LocksMoveBack` states
  the shape of the new locks, and `MovesBack` also keeps the expiry (a strengthening). Through
  `FastUpdateAt`/`FastLockAt` the scope of A1.2, A1.5, A1.9 and C1.1 covers the fast locks
  of vetoed updates (their arguments read the counted votes and `Carry`, not the record). No coefficient depends on
  the rule. The LaTeX is `specs/goldilocks/tex/goldilocks-spec.tex` §"Locks" and §"Confirmation" (claims OC1).
  Witnesses at `k = 6`, `c = 2`: `ConsensusLeanTest/Goldilocks/AC/GradedLocks.lean`.
- **Full-tree fallback for an honest vote's head.** `tryVote` walks the viable tree of `AC.voteDomain`: the voter
  block tree when its viable tree in the current frame is nonempty, else the whole frame tree. `voterBlockTree`
  keeps its meaning, so `ViableAtVote` and every trusted statement are unchanged in meaning: the smallest trusted
  diff.
- **`ac_to_fg` returns only `fg_confirmed`** (or `⊥`). Nothing read the returned head: the node discards it, and
  under loose BJ the finality pair comes from `finality_pair(Λ, σ_e)` on the source's entry state. So
  `ACInterface.toFG`, `AC.acToFG` and `Node.acToFG` have no head component; requirement 1 (`ReqHeads`) has no
  returned-head clause, requirement 2 (`ReqSource`) has no "the returned head extends it", and `Compose.SourceHeld`
  has no such conjunct. No consumer of either fact existed, so they were dropped rather than restated on `ac_head`.
  The node and the family behave as before (only an unread return value went), and the LaTeX (SPEC requirements 1
  and 2, claims A0.6) agrees.
- **Unlocking is frame-dependent.** A proposer's lock surviving its own `unlock` does not imply that it
  survives a voter's `unlock`: `opponents` counts only support votes whose heads are in the frame's tree.
  A voter whose `Σ.F` is below the proposer's can count more opponents against the same votes.
  `unlockTarget_frame_dependent` (`ConsensusLeanTest/Goldilocks/AC/UnlockFrame`) demonstrates this at the
  lock-code level, not in a reachable run satisfying the premises of claims HS.3. The retired phase-service
  proof covered only the after-`r` part of HS.3; the first part was not proved.

- **Only the highest live lock counts.** The veto (`conflictsWithLock`), the anchor (`getAnchor`) and the deep
  anchor (`deepAnchor`) all read one block, `highestLiveLock`: the highest block of the live locks, fast or slow
  (`deepest` of `liveLockBlocks`, equal depths broken by the smaller root), or `none` when no lock is live. A result
  is vetoed when a highest live lock exists and the result conflicts with it; the anchor is the higher of it and
  `F`; the update's path filter and the optimistic clause go through `conflictsWithLock`, so they become
  single-block tests with no change of text in `Confirmation`. Reason: one rule is read in three places, and the
  invariant already makes the live lock blocks of a lawful run a chain (`live_locks_chain`), so the highest block
  is the whole of the lock effect there. The old forms agree with the new ones on a frame where the projected live
  lock blocks form a chain, and `getAnchor` agrees on every `FrameOK` frame. They can differ on a lock set whose
  live blocks are siblings: for siblings `H` and `K` with `H` the higher, the old veto rejects the candidate `H`
  (it conflicts with `K`), the new one accepts it. Such a set does not arise on a lawful run from a start that
  preserves the invariant. Where it can arise, the meaning of a raw definition changes: the write helpers
  `newLocksM` and `updateConfirmationM` (they read the veto from an arbitrary lock set), the raw predicates
  `FastUpdateAt`, `SlowLockAt` and `OptimisticLockAt` (the last through `optimisticSelect`, whose candidate test
  contains the veto), and the trace shapes that do not constrain the stored locks: `ReachableAtUFrom` from an
  arbitrary `s₀`, `ACLocalRunU` from an arbitrary `ini` (no `VoteStart`), and `ACLocalRunStep` replacement
  outputs (`lawful` constrains the oracle lock set, not the output). `UpdateAt` and `ResultAt` read no veto or
  anchor and are unchanged; `deepAnchor` is definitionally unchanged. The test
  `highest_lock_sibling_tip` states the new behaviour on such a set, and the singleton-lock rejections are
  unchanged. The pq-dc specification follows after this lands.

### Committee modelling

- **One family for every vote binding.** `goldilocks S` is the Goldilocks family at a
  `Setup` with a mandatory `VoteBinding`: the signing kinds, their public selection at each population, the participation
  kind, and a proof that every selection is nonempty at a nonempty population. The population binding `stock` has
  no kind; `committee sel hsel` has the one historical vote kind `VoteKind.vote`, selected by `sel`. Codec, state
  machine and step order are the same for every binding.
- **The population binding is the specification.** The specification's committee of every slot is all of `V`, and
  `goldilocks {S with vote := stock}` selects it explicitly. At `stock` every committee definition reduces to the
  specification's: votes are signed in the poll role, `mayVote` holds at every slot, `committeeSize = n`, and the
  committee clause of `System.Outage` at the Goldilocks contract (committee look-ahead `5 ≤ 5`, the population
  one) reads full committees, where `EtaSleepyOn.committee_univ` derives it from the population clause.
  The test `ConsensusLeanTest/Goldilocks/VoteBinding.lean` exercises a proper-subset binding of one key per
  slot. Which certified statement holds at which binding is in §"Trusted surface and Challenge scope".
  Stock-only consumers specialize binding-generic queries explicitly at `goldilocks {S with vote := stock}`. The growing queries `FinalQueryAt`, `HealthyPreparationQueryAt` and `ConfirmedQueryAt`, and the final-window extraction, take every `S : Setup`; this does not by itself generalize every supplier or the endpoint. Their stock users pass `{S with vote := stock}`.
  The trusted statements and `meetsObligations_growing` hold at every vote binding
  (`goldilocks S`, for every `S : Setup`). Source contract assumptions
  and coefficients retain their original setup index; stock query consumers reconstruct the same assumption
  fields locally when the query requires the updated setup index.
- **Votes leave through the poll outbox and are signed in their historical role (`candidateRole`).** No binding
  schedules a committee duty (`kinds := []`): the AC emits a vote at a delivery or a tick, the shape queues it, and
  the next selected poll releases it, possibly in a later slot. The generic `candidateRole d m` names the role
  that authorizes candidate `m` of duty `d`; the engine signs a candidate only if the node's key is selected for
  both the duty's role and the candidate's role (`Run.signedCandidate`). Goldilocks's `VoteBinding.candidateRole`
  gives a canonical vote of slot `s` the role `voteRole s` (`.duty s .vote` for a committee, `.poll` for `stock`)
  and leaves every other body in its duty's role. Reasons: this is the per-candidate historical role, so
  a vote's signature binds its slot's committee whatever its release time, and `Credentials` forces every signer,
  faulty ones included, to be selected for the role it claims; poll scheduling and release order stay those of
  the population binding. Restricting `candidateRole` to duty roles was rejected: the population vote role is
  `.poll`, which is not a duty role, and `Credentials` already ties every claimed role to the signer's selection.
- **The `mayVote` gate.** `ACState.mayVote s` is the node's own permission to vote in slot `s`. For a committee
  binding, `installVote` sets it at `init` from the actual own-role membership the engine passes
  (`mayVote s = p (voteRole s)`), and it is kept across restarts (§"Correctness and the review statements");
  `stock` leaves it `true`. `tryVote` runs its guards and records `votedSlot`
  whether or not the permission holds, and admits, emits and optimistically checks its own vote only when it
  holds. Reasons: a non-member never signs a vote, so the honest pools and views hold only committee votes (P and
  T below); the AC reads its permission as state, never a selection; a denied slot is spent as a cast one is.
- **Thresholds count the committee.** `ACParams.committeeSize` (`VoteBinding.committeeSize`: `n` at `stock`,
  `min m n` for `.sized m`, `|keys|` for `.fixed keys`) is the denominator of the fast test
  (`committeeSize ≤ 2·score`), the optimistic test (`3·committeeSize ≤ 4·|voters|`) and the unlock bound
  (`2·|opponents| < committeeSize`). The AC step statements read a slot dictionary `CommitteeDict` of
  `committeeSize` members per slot with three facts: P (`CommitteeP`, honest pools and optimistic-check states hold
  only committee signatures), T (`CommitteeT`, the merged views of honest votes count only committee members; membership, not signatures: a counted declared head vote need not have been signed) and CS (`FaultBoundK`, fewer
  faulty than honest, awake and joined members). `CommitteeDict.BindsSel` is the one link from a dictionary to the
  run's actual selection of `voteRole s`.
- **Statements at population-sized committees take the size equation as a premise.** The run records
  `GoldilocksRun`, `Growing.GoldilocksRun`, `AC.ACRun`, `AC.ACRunU` and `AC.Growing.ACRun` state the
  run and trace laws only, for every vote binding, and carry no committee size. A milestone statement proved or
  stated for population-sized committees takes `sp.committeeSize = sp.n` as a premise (as the `stock` field of
  `AC.HealthyBaseU` does). The growing-fault R.2 rows
  `Regimes.Growing.IncludeSleepy` and `GrowSleepy` (`Results/Statements/SleepyGrowth`) are stated at a slot
  dictionary `K` instead: from its committee start, with its committee facts and its committee support
  `CommitteeSleepy`, and no size equation. So are the static healing statements: the HS shared premises
  `Healing.HSShared` take a slot dictionary `K` and carry its committee facts
  (`Compose.Growing.CommitteeFacts` at the constant honest set: committee sizes, P and the gate; it has no
  `hFrame` premise on the blocks of frames, since a valid block may declare a non-member, and T follows from P)
  and CS2 for every slot after the slot of
  `ḡ` (`twoK`; no count at a slot that starts at or before `ḡ`); the retired HR.3, HS.1, HS.2 and HS.4 ran
  from `K`'s committee start. CS (`FaultBoundK`) is not a premise: the proofs
  derive it where they count, at slots whose previous slot starts after `ḡ`. The AC healing bundle
  `HealthyBaseU` (`Milestones/Statements/Healing/ACU`) and the proof-side `AC.HealthyBase` built on it
  carry the size equation as a field;
  `GoldilocksRunData`, the run conjunct of `GoldilocksHealingData`, does not: its `Run` equation is the
  committee-start run with `0 < committeeSize`, every slot committee of size `committeeSize`, and
  `NoCollRun → CommitteeFacts`, and its `start` equation is the committee start.
  The lemmas on those chains take it as an explicit
  argument `hstock`; at the population binding it holds by `rfl`. No certified statement reaches any of them;
  each is the population-binding case of a statement whose committee form is not stated. Reason: the run records
  hold at every binding, so the premise marks exactly the statements that need population-sized committees.
- **No bridge from a growing-fault milestone statement to its static counterpart is kept** (the `*_of_growing`
  theorems at `H := fun _ => H₀`, for AC, Compose, FGStore, Healing and Regimes, with the `*_const` vocabulary
  lemmas only they used), since none has a caller: a retained result is stated and proved in its growing or committee
  form, and agreement with the static form is not a check. The one constant-set lemma kept is
  `Growing.LocalRun.const_iff` (`Lemmas/Growing/Run/Const`), which downstream code uses. For the same reason,
  `Healing.Growing.ResetExistence.exists_reset` is not kept either.

### Layout of the instance proofs

- **Simulation and obligations are separate closures.** The proofs split by import closure into
  `Lemmas/Simulation` (the simulation interface and its proofs, namespace `Goldilocks.Simulation`), which
  never imports the obligations, and `Lemmas/Obligations` (namespace
  `Goldilocks.Obligations`). The field theorems of the obligations proof
  (`Lemmas/Growing/Obligations/Concrete`) follow `MeetsObligations`: `meetsObligations_*_growing`, with the
  endpoint `Growing.meetsObligations_growing`; there is no separate constant-fault assembly.
  Block-acceptance names (`accepted_tree`, `accepted_in_view_at`, `accepted_child_decodes_at`, …) are a different concept.
- **`Generic` names the interface family.** The namespace `Consensus.Goldilocks.Generic` holds the interface
  contracts `ACRun`, `ACHealing` and `ACCorrectLocal` (`Milestones/Statements/Generic`) and their suppliers. The
  name does not claim that every declaration in the namespace is protocol-independent. Concrete Goldilocks members
  include the adapters in `Lemmas/Growing/Simulation` (`GoldilocksBridge`, `GoldilocksClaimSuppliers`,
  `GoldilocksHealing`, `GoldilocksLocal`, `GoldilocksReadPoint`, `SleepyWindows`),
  `Lemmas/Growing/Healing/Supply/Fields`, `Lemmas/Growing/Healing/CommitteeFaults`,
  `Lemmas/Growing/Outage/ReadPoint`, the `Generic.SleepyLayer1` statements with their proofs in
  `Lemmas/Growing/Sleepy/Node/{Layer1,Layer1Proofs}`, and the contract
  `Milestones/Statements/Compose/GoldilocksBridge`. Placement and the checked imports (`scripts/boundaries.toml`)
  enforce the statement/proof separation, not the namespace.
- **The Baseline sheet and its tests were removed.** The earlier pinned properties sheet was never approved and
  was off every live path: nothing in the closure of `Challenge`, `Solution` or the obligations endpoint imported
  it. The positive controls keep their own copy of its schema and skeleton (`Tests.Controls.ctrlSchema`,
  `ctrlSkeleton`).
- **The outage frame step reads named blocks, not carrier entries.** At a restored vote the outage proof
  (`Lemmas/Growing/Outage`, stock and selected) takes the batch walk in the Hi case too, with `P` viable at the
  vote by G4 in the frozen vote domain (`viable_at_vote_witnessed_at`, `viable_at_vote_of_hi_at_with`), not by
  the Hi head walk through G3′ (`above_of_hi_height_at`, which stays defined). The finalized-block fallback of
  source support follows a quorum of target votes for `Σ.F` (`cache_target_quorum`), not the progress rows of
  its carrier. Both hold for the current FG rules and also for a proposed witnessed-timeout rule, under which a
  current-height timeout counts for progress whatever block it names. The modules under
  `Lemmas/FGStore/Witnessed` and `Outage/Witnessed*` prototype that rule; it is not adopted, and today's run
  reads its stores as witnessed stores with `K = Σ.T`. Open: the selected (VA) (`held_candidate_of_rows_with`)
  still reads crossing rows that name the carrier entry.

## Final liveness

- **Final recurrence is a good window every `X` slots.** The final pattern is a bounded window of honest ready
  proposers with a fixed internal span, repeated with an arbitrary outer gap `X` (`.recur`). `δ_t` may depend on the
  internal span, never on `X`; no local parameter may silently depend on `X`.
- **Route A, four anchors.** `finalWindow A = [0, c, 2c, 3c]` at `c = fgSlots` (span `3c`, `[0, 2, 4, 6]` at
  `fgSlots = 2`), with the timeout `3·fgSlots ≤ δ_t`. The window coverage comes from the anchor route
  (`cacheCoverage_of_anchor_window_upTo_at`, `Lemmas/Growing/Obligations/Healthy/WindowAnchorRoute`): honest proposers
  only at the four anchors, three anchor steps of `c`, and `P₃.slot ≤ P₀.slot + δ_t`. Only this coverage lemma needs
  the span bound; the seed needs `δ_t ≥ 4`. `δ_t` is a fixed constant, independent of `X`; tolerance keeps
  `X = span + 2` as an existential witness only, and every leaf stays valid for all positive `X`. The row delay
  enters only through the rise timeout `6Δ + ΔF ≤ 4Δ·δ_t`, paid by `3c ≤ δ_t`; the transport runs at the actual
  protocol FG delay `protoFGDelay` (`FinalQueryAt.hsSharedUpTo_at`).
- **The good window requires inclusion only of current-entry attestations.** P5 of `Store.GoodWindow` (`Store.HonestProposal`
  and its growing copy) asks the honest proposal to include the pooled attestations for its parent's current entry
  (its height and entry, target or timeout), not every pooled attestation valid against the parent's state (CLAIMS
  P5, `proposal_attestations`). No FG liveness lemma uses the older votes that `valid_attestation` also accepts (a
  lower height with a pending finality pair): every pending pair a lemma finalizes is finalized through the finality
  pair of the current entry's target attestations. The pending list keeps only the newest pair (`K_W = 1`).
  So G1.6–G1.8 are stronger, and the statement shows that liveness does
  not need old votes. C1.2's conclusion, a literal good window, is weaker in that field alone; the composition still
  proves it from `proposal_attestations`, and every consumer builds against the narrower field.
- **Other routes.** The first-crossing/bounded-crossing assembly (`[0, δ_t − 1, δ_t + 1, δ_t + 3]`, `δ_t ≥ 4`) is
  retired. The two-proposer route (route B) is parked: it has no proved supplier.

## Trusted surface and Challenge scope

- **Challenge declares nine statements**: the five generic review statements
  (`Review.ObligationsSufficient`, `ObligationsSufficientOn`, `RegimesRealizable`, `LogFaithful`,
  `HeldIffServed`), the Goldilocks endpoint and headline, `MeetsObligations` and `GoldilocksCorrect`
  (§"Adversary growth"), the headline's explicit-excuse form `GoldilocksCorrectWithExcuses`, and the ePBS
  Goldilocks headline `EpbsGoldilocksCorrectAll` (G4(a) with no restriction of its valid runs, for every parameter
  set with `3 · fgSlots ≤ timeout`, `2 ≤ fgSlots` being the standing bound of `EpbsParams`, and every finite
  validator type; and, for every parameter set, the laws, non-framing, nesting and final monotonicity on every
  valid run, and accountable safety up to hash collisions; in its own module
  `Instances/EpbsGoldilocks/Statements/Correct`, because every closed `Prop` of a milestone statements module is
  a root). The other ePBS claims (G4(b), G4(c), G5, economics) stay proved lemmas.
  Reason: keep the trusted surface to the generic definition
  of a correct protocol plus the Goldilocks endpoint and its headline forms, and the ePBS headline. The other Goldilocks milestones (M₁, FGStore, ACBase, ACSteps, Compose, Persist, Regimes,
  Service, Healing) and the other ePBS milestones are means to the headlines, not claims a reviewer must read.
  - They stay proved and built as ordinary lemmas, but are not comparator roots and not trusted: their statement
    modules, and every declaration of the instance Spec that only they reach (a compiled walk of the statement
    closure of the nine roots, types and definition bodies, not proofs), live with unchanged names and bodies in
    the untrusted `Instances/Goldilocks/Milestones/` and `Instances/EpbsGoldilocks/Milestones/` layer families.
    They mirror the Spec/Statements sub-layers, so the allow matrix carries over; they allow `@[expose]` (the
    statements are unfolded by their proofs and tests) and no `sorry`, which is why they are not `Lemmas`.
  - What the nine roots reach stays in `Spec/`, `Statements/Obligations`, `AsChainShape.lean` and the ePBS
    `Spec/` and `Statements/`, protected; a
    `protected` layer may import only trusted and protected layers (check-boundaries.py), so that closure cannot
    reach Milestones.
  - The milestones stay gated: `ConsensusLeanTest/MilestoneAxioms.lean` states and axiom-pins each, and check.sh
    step 3b audits the closure of the `proved_milestone_modules` like the solution's. Their mapping rows read
    "proved (lemma)".
- **The certified pair is the growing-fault pair.** `MeetsObligations` and `GoldilocksCorrect` in
  `Statements/Obligations` are the Challenge, Solution and comparator roots `meetsObligations` and
  `goldilocksCorrect`; no constant-fault form of them is stated, and the endpoint's realizability witness reads the
  certified endpoint directly.
  `Review.ObligationsSufficientOn` stays a root; it states correctness on a class of runs, which the
  constant-fault rejection tests use.
- **`AsChainShape` keeps its `stock` defaults.** The trusted `AsChainShape` API defaults its vote binding to
  `stock` at its optional vote-binding parameters (the section variable at `AsChainShape.lean:290` and the
  named defaults). The Challenge and Solution roots state their binding
  explicitly (`goldilocks S`, for every `S : Setup`), so the reviewed roots carry the arbitrary-binding result; the
  explicit binding protects those roots, not an arbitrary caller that omits the binding. No change to the defaults
  is planned: removing them is a separate trusted API migration that needs maintainer approval.
- **The headline statement `GoldilocksCorrect`** is certified next to `MeetsObligations`: for every setup,
  assumption set and finite validator type, the Goldilocks family in the general execution model is an L0
  `CorrectProtocol` at `goldilocksContract A (contract_coefficients S A)`, conjoined with that contract's
  `Params.OptimalFaultTolerance`. The correctness conjunct is the composition of
  `MeetsObligations` with `Review.ObligationsSufficient` (proved in `Solution` by `ShapeObligations.correct` of
  `meets_obligations`), with their parameters and no further hypothesis. The optimality conjunct adds
  `Params.OptimalFaultTolerance` to the trusted reach without adding a Challenge root. It states correctness
  and optimality in one
  place, so a reader need not compose the two statements.
- **Non-framing is the protocol's obligation; the engine has no slashing protection.** `releaseAll` checks only
  carried objects and dependencies. `ShapeObligations` (and `ShapeObligationsOn`) require `GuardIdleAlways F`:
  on every valid run of the compiled family no candidate fails `protects` (`Run.GuardIdle`, `Spec/Model/Guard`),
  so honest code never signs an object that conflicts with itself or with an own-signed object its node has seen;
  `sysOf_nonFraming` derives the `nonFraming` row from it. The statement speaks of candidates before release, since
  a statement about released objects would hold by an engine filter alone. The obligation is unrestricted in
  `ShapeObligationsOn`, like admissibility: it is a property of honest code, not of the environment point.
  `RegimesRealizable` needs no such premise: realizability asks for no conviction-free
  run (`coverage` no longer states one). Goldilocks discharges the obligation with `Simulation.guardIdle` (the FG
  record `Λ`, G0.5), so `GoldilocksCorrect` needs no separate guard conjunct. This removes the earlier model
  adequacy assumption that the deployed client implements persistent slashing protection.
- **The full endpoint subsumes the interim outage and sleepy roots.** `MeetsObligations` and both
  headline forms cover `goldilocks S` at every `Setup`, at the same obligations contract, with no
  added hypotheses. Its `ShapeClaimsAt` fields `persists`, `sleepySafe` and `sleepyLive` retain the
  complete outage and sleepy claims, so the separate comparator roots and their forwarding proofs
  are removed. This is subsumption, not equivalence of those rows to the full endpoint.
  The committee-native regimes retain population and selected-committee participation; sleepy
  liveness retains whole-run proposer progress. The proper-subset binding
  `AsChainShape.Regression.committeeOne` and its clean outage and sleepy witnesses remain
  (`Obligations.Test.Contract.goldilocks_committeeOne`, `committeeOne_outage_witness`,
  `committeeOne_sleepy_witness`): no wrapper deletion weakens their nonvacuity coverage.
- **The simulation interface and canonical trace are proof-side.** The Refinement simulation interface and the
  canonical trace construction are in the non-exposed `Lemmas/Simulation/{Interface,TraceDefs}`, with
  characterising lemmas for proof consumers; the digest adapter `dgOf` and the delivery relation `DeliverSeq` sit
  beside their only users there. Collision transport still targets the trace constructed from the engine run. The
  endpoint proof uses the construction and is axiom-audited; it is not material the endpoint's statement reader must
  trust. The milestone statements and this interface are placed differently on purpose: redoing the milestone
  modules with characterising lemmas would be a large diff for no gain in review surface.
- **Protocol instance files are trusted.** Every protocol instance's `Spec`, `Statements` and `AsChainShape.lean`
  are in `trusted_paths`, and their layers are `protected`, so check-boundaries.py requires them to be covered.
  Goldilocks is the only instance.
- **The Shape examples are not on the trusted surface.** `ConsensusLean/Examples/Shape/{Bft,Streamlet,Tendermint}`
  form one unprotected `Examples` layer. Reason: they are demonstrations of `Shape` (contract values with fit and
  tolerance proofs), not protocol instances, and no Challenge or comparator statement reaches them (a compiled
  inventory finds all their declarations outside the statement and proof closures of the roots).
  `Blocks.Pattern.range` and the `Recurrence.BadSlotSlack` decidability instance stay in `Spec/Blocks/Progress`,
  since `Lemmas/Blocks/Facts` and the tests use them too.
- **As much as possible stays off the trusted surface**: a definition that no Challenge statement needs moves to an
  untrusted layer, keeping its name and body.

## Repository, toolchain and trust checks

### Foundations

- **Own repository**, Lean and Mathlib v4.35.0. License Apache-2.0, as the Verified-zkEVM Lean libraries (ArkLib,
  CompPoly, VCVio) and Mathlib; vendored copies keep their own licences.
- **Rules about the project's structure rest on external precedent**, not on the authors' own projects.
- **One certified library** `ConsensusLean`, with layers as module prefixes and a source-level boundary checker
  with one configuration (`scripts/boundaries.toml`) instead of Mathlib's `directoryDependency`.
- **`import all` only in tests.** Whole-file `@[expose]` in Spec and Statements (and the Milestones layers); none in
  Lemmas, Proofs and `Main`, so a proof edit rebuilds one module.
- **Proof debt as in FLT and Carleson**: `sorry` only under `Lemmas/` and `Proofs/`, never an axiom; certified
  means the closure of `Solution`, audited on every change; kernel replay and the comparator run nightly and at
  milestone acceptance.
- **Depth, cones and critical path are reports, not gates**; the one-module rebuild property is a canary; chains
  are allowed inside a milestone.
- **A light roadmap with checked names** (`docs/roadmap.md`) rather than a blueprint; leanblueprint becomes worth it
  with a second instance or outside contributors. The Spec package split waits for reuse outside the project.

### Checks

- **Trust checks reuse existing tools** (EthLib check-decls, leanchecker, `#guard_msgs` axiom pins, `lake check`,
  `lake comparator`, axiom-audit) with thin glue; a home-grown checker was abandoned. turbo-lean is optional, for
  per-declaration re-checks only. `lake check` and the comparator run in a bubblewrap sandbox, which is installed
  where the full checks run (the `full` workflow and the development setup); without it they are skipped and
  listed as CI-only.
- **CI is GitHub Actions.** `check` (`.github/workflows/ci.yml`) runs the fast tier and the review boundary on
  every pull request and every push to `main`; `full` (`full.yml`) runs the full tier nightly, on
  `milestone*`/`release*` tags and on demand. Green CI is the GitHub check of the commit; full-tier certification
  is a passing `full` run of the named commit. Reason: the standard public runners are free for a public
  repository, and a fresh hosted runner is the sandbox for a head's code. PRs run on `pull_request` (never
  `pull_request_target`) with a read-only token and no secrets.
- **Commit emails are checked against a public allowlist.** `scripts/check-commit-emails.py` checks the author,
  committer and `Co-authored-by:` addresses of every new commit against `scripts/commit-emails.toml` (GitHub
  `users.noreply.github.com` addresses and the named service identities); it runs in `check` on every PR and main
  push and in `scripts/push-main.sh` before the push, and a failure names the commit and field, never the address.
  Reason: no private address is ever written to the repository or a log. CI detects an upload after the fact;
  push-main stops a landing before it.
- **Declarations a pinned downstream consumer names are kept.** A declaration that a pinned downstream consumer
  names directly carries the docstring note "Kept for a downstream consumer.", whether or not this repository
  also uses it. Its transitive dependencies stay protected through the consumer's elaborated closure without a
  note: a deletion sweep checks that closure before it removes a declaration that is unused here. The protection
  is the elaborated closure, not the presence or absence of a note.
- **Trusted-surface changes are recorded, not gated.** Every non-merge commit that touches a path of
  `trusted_paths` carries a line `Trusted-surface: <what changes and why>`, checked by `scripts/review-boundary.sh`.
  Reason: there are no review gates; the line keeps every trusted change visible and is machine-checked.
- **There is no `.github/CODEOWNERS`**: Code Owner review would be a review gate.

## Open questions

- **Sleepy row-independence.** Do the sleepy claims hold at every `ΔFG > 0`, as `System.Sleepy` (no ratio) states,
  for every family? Goldilocks's `sleepySafe`, `sleepyLive` and `persists` are proved with no ratio premise, for
  each positive `ΔFG`, in the two-bound model (`Obligations.Growing.meetsObligations_growing`, standard axioms). That
  model still imposes finite row delivery at `ΔFG`: `System.Sleepy` contains `PSync 0` and `System.Outage` contains
  `OutageNet`, whose `fgAtts` clause delivers rows by `ΔFG`. This is not independence from any row-delivery
  assumption, and it does not allow unbounded or missing delivery. Generically the question is open.
- **All-occurrences provenance.** Collision transport targets the constructed trace; provenance over all
  occurrences, including refused calls and non-honest nodes, is not stated.
- **The first part of claims HS.3** (§"Goldilocks model choices"): neither a proof nor a counterexample is known.
- **Contracts whose numbers depend on the run's delays**, rather than fixed `ΔAC`-coefficients, are deferred.
