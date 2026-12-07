# Native N&C re-derivation status (branch `native/nc-rederive-20261207`)

Base: foundation-ax v0.2.0 (fa2a566), Lean v4.36.0, Mathlib 8b36beaa, AxQMLib 1bc3602.

## Claim

**N&C-independent, AxQMLib-API-dependent.** The 22 frontier constants (and their whole 48-constant
N&C closure) are re-derived in `QITFoundation.Native.*` without importing, or transitively depending
on, any `AxQM.NC.*` module. The proofs still use AxQMLib's non-N&C API (Postulates/API, Core, ToMathlib),
which is where the heavy results (SSA, Lieb-type concavity, Uhlmann ingredients) live. They are **not**
derived from the AxQM postulates plus Mathlib alone. The native modules are adapted copies of the
AxQMLib N&C chapter files with the namespace moved to `QITFoundation.Native` and dot-notation on
native constants rewritten to explicit calls.

## Layout

- `QITFoundation/Native/NC/**` (17 modules) + aggregator `QITFoundation/Native/NC.lean`, library `QITFoundationNative`.
- `QITFoundation/Native/Bridge/NC.lean`, library `QITFoundationNativeBridge` (imports `AxQM.NC.*` on purpose; never imported by the native library).
- `scripts/native-nc/NativeNCAudit.lean`: no `AxQM.NC.*` module imported; every native constant (internal included) uses only propext/Classical.choice/Quot.sound; no non-internal native constant reaches an `AxQM.NC.*` constant through its type/value closure.
- `scripts/native-nc/NativeNCBridgeAxioms.lean`: axioms of every Bridge lemma, and `isDefEq` of each native def vs its AxQMLib def.
- `scripts/native-nc/NativeNCBridgeLevels.lean`: universe parameters plus `isDefEq` of type and value for every native constant vs its AxQMLib counterpart (output: `evidence/native-nc/bridge-levels.txt`).
- `scripts/native-nc/gen_bridge.py`, `scripts/native-nc/rewrite_dots.py`: generators used.
- `QITFoundation.lean` and the default `QITFoundation` library are unchanged.

## Results

- `lake build QITFoundationNative QITFoundationNativeBridge`: success (`evidence/native-nc/build-native-and-bridge.log`).
- Native audit: 0 `AxQM.NC.*` modules imported; 82 constants (3 internal); 0 axiom violations; 0 constants reaching `AxQM.NC.*` (`evidence/native-nc/native-audit.log`).
- Bridge: 77 lemmas `@QITFoundation.Native.X.{us} = @AxQM.X.{us} := rfl` with explicit universes; all built; all use only propext/Classical.choice/Quot.sound; 12 native defs compared by `isDefEq`, 0 unequal (`evidence/native-nc/bridge-axioms.log`).
- No Bridge lemma resisted `rfl`; nothing is covered by the `isDefEq` check alone.
- No `sorry`, `native_decide` or new `axiom` in the added files.

## The 22 frontier constants

| Constant | Kind | Native file | Bridge lemma | Status |
|---|---|---|---|---|
| `PureState.dilatedJoint` | def | `QITFoundation/Native/NC/Ch12/Exercise12_15.lean` | `QITFoundation.Native.Bridge.PureState.dilatedJoint_bridge` | proved; audit ok; bridge rfl ok |
| `PureState.dilatedJoint_toState` | theorem | `QITFoundation/Native/NC/Ch12/Exercise12_15.lean` | `QITFoundation.Native.Bridge.PureState.dilatedJoint_toState_bridge` | proved; audit ok; bridge rfl ok |
| `PureState.exists_evolution_tmul_id_evolvePure_eq` | theorem | `QITFoundation/Native/NC/Ch2/Exercise2_81.lean` | `QITFoundation.Native.Bridge.PureState.exists_evolution_tmul_id_evolvePure_eq_bridge` | proved; audit ok; bridge rfl ok |
| `State.coherentInfo` | def | `QITFoundation/Native/NC/Ch12/CoherentInformation.lean` | `QITFoundation.Native.Bridge.State.coherentInfo_bridge` | proved; audit ok; bridge rfl ok |
| `State.coherentInfo_le_vonNeumannEntropy` | theorem | `QITFoundation/Native/NC/Ch12/CoherentInformation.lean` | `QITFoundation.Native.Bridge.State.coherentInfo_le_vonNeumannEntropy_bridge` | proved; audit ok; bridge rfl ok |
| `State.condVonNeumannEntropy_concave` | theorem | `QITFoundation/Native/NC/Ch11/Exercise11_25.lean` | `QITFoundation.Native.Bridge.State.condVonNeumannEntropy_concave_bridge` | proved; audit ok; bridge rfl ok |
| `State.dilatedChannel` | def | `QITFoundation/Native/NC/Ch12/Problem12_1.lean` | `QITFoundation.Native.Bridge.State.dilatedChannel_bridge` | proved; audit ok; bridge rfl ok |
| `State.dilatedChannel.eq_1` | theorem | `QITFoundation/Native/NC/Ch12/Problem12_1.lean` | `QITFoundation.Native.Bridge.State.dilatedChannel.eq_1_bridge` | proved; audit ok; bridge rfl ok |
| `State.dilatedChannelOnRight` | def | `QITFoundation/Native/NC/Ch11/Theorem11_15.lean` | `QITFoundation.Native.Bridge.State.dilatedChannelOnRight_bridge` | proved; audit ok; bridge rfl ok |
| `State.dilatedJoint` | def | `QITFoundation/Native/NC/Ch12/Exercise12_15.lean` | `QITFoundation.Native.Bridge.State.dilatedJoint_bridge` | proved; audit ok; bridge rfl ok |
| `State.dilationEnv` | def | `QITFoundation/Native/NC/Ch12/Exercise12_15.lean` | `QITFoundation.Native.Bridge.State.dilationEnv_bridge` | proved; audit ok; bridge rfl ok |
| `State.entropyExchange` | def | `QITFoundation/Native/NC/Ch12/CoherentInformation.lean` | `QITFoundation.Native.Bridge.State.entropyExchange_bridge` | proved; audit ok; bridge rfl ok |
| `State.entropyExchange_eq_vonNeumannEntropy_dilationEnv` | theorem | `QITFoundation/Native/NC/Ch12/Exercise12_15.lean` | `QITFoundation.Native.Bridge.State.entropyExchange_eq_vonNeumannEntropy_dilationEnv_bridge` | proved; audit ok; bridge rfl ok |
| `State.eq_tmul_of_isPure_reducedRight` | theorem | `QITFoundation/Native/NC/Ch11/Subadditivity.lean` | `QITFoundation.Native.Bridge.State.eq_tmul_of_isPure_reducedRight_bridge` | proved; audit ok; bridge rfl ok |
| `State.isGreatest_norm_overlap_purification` | theorem | `QITFoundation/Native/NC/Ch9/Theorem9_4.lean` | `QITFoundation.Native.Bridge.State.isGreatest_norm_overlap_purification_bridge` | proved; audit ok; bridge rfl ok |
| `State.reducedLeft_dilatedJoint` | theorem | `QITFoundation/Native/NC/Ch12/Exercise12_15.lean` | `QITFoundation.Native.Bridge.State.reducedLeft_dilatedJoint_bridge` | proved; audit ok; bridge rfl ok |
| `State.reducedRight_dilatedChannelOnRight` | theorem | `QITFoundation/Native/NC/Ch12/CoherentInformation.lean` | `QITFoundation.Native.Bridge.State.reducedRight_dilatedChannelOnRight_bridge` | proved; audit ok; bridge rfl ok |
| `State.reducedRight_dilatedJoint` | theorem | `QITFoundation/Native/NC/Ch12/Exercise12_15.lean` | `QITFoundation.Native.Bridge.State.reducedRight_dilatedJoint_bridge` | proved; audit ok; bridge rfl ok |
| `State.vonNeumannEntropy_le_reducedLeft_add_reducedRight` | theorem | `QITFoundation/Native/NC/Ch11/Subadditivity.lean` | `QITFoundation.Native.Bridge.State.vonNeumannEntropy_le_reducedLeft_add_reducedRight_bridge` | proved; audit ok; bridge rfl ok |
| `State.vonNeumannEntropy_mix_le'` | theorem | `QITFoundation/Native/NC/Ch11/Theorem11_10.lean` | `QITFoundation.Native.Bridge.State.vonNeumannEntropy_mix_le'_bridge` | proved; audit ok; bridge rfl ok |
| `State.vonNeumannEntropy_reducedRight_sub_reducedLeft_le` | theorem | `QITFoundation/Native/NC/Ch11/TriangleInequality.lean` | `QITFoundation.Native.Bridge.State.vonNeumannEntropy_reducedRight_sub_reducedLeft_le_bridge` | proved; audit ok; bridge rfl ok |
| `holevoBound_of_chi_monotone` | theorem | `QITFoundation/Native/NC/Ch12/Problem12_1.lean` | `QITFoundation.Native.Bridge.holevoBound_of_chi_monotone_bridge` | proved; audit ok; bridge rfl ok |

`State.dilatedChannel.eq_1` is the equation lemma Lean generates for `State.dilatedChannel`; it is bridged explicitly.

## Other native constants (rest of the 48-closure and helpers)

| Constant | Kind | Native file | In 48-closure |
|---|---|---|---|
| `PureState.IsProduct` | def | `QITFoundation/Native/NC/Ch2/Exercise2_78.lean` | yes |
| `PureState.isProduct_iff_isPure_reducedLeft` | theorem | `QITFoundation/Native/NC/Ch2/Exercise2_78.lean` | helper |
| `PureState.isProduct_iff_isPure_reducedRight` | theorem | `QITFoundation/Native/NC/Ch2/Exercise2_78.lean` | yes |
| `PureState.isProduct_iff_schmidtNumber_eq_one` | theorem | `QITFoundation/Native/NC/Ch2/Exercise2_78.lean` | yes |
| `PureState.schmidtNumber_eq_rank_reducedLeft` | theorem | `QITFoundation/Native/NC/Ch2/Problem2_2.lean` | yes |
| `PureState.schmidtNumber_eq_rank_reducedRight` | theorem | `QITFoundation/Native/NC/Ch2/Problem2_2.lean` | yes |
| `State.abs_vonNeumannEntropy_sub_le_fannes` | theorem | `QITFoundation/Native/NC/Ch11/Theorem11_6.lean` | yes |
| `State.abs_vonNeumannEntropy_sub_le_fannes_weak` | theorem | `QITFoundation/Native/NC/Ch11/Theorem11_6.lean` | helper |
| `State.coherentInfoComp` | def | `QITFoundation/Native/NC/Ch12/CoherentInformation.lean` | helper |
| `State.coherentInfoComp_le_vonNeumannEntropy` | theorem | `QITFoundation/Native/NC/Ch12/Exercise12_15.lean` | helper |
| `State.coherentInfoOfState_dilatedChannelOnRight_le` | theorem | `QITFoundation/Native/NC/Ch12/CoherentInformation.lean` | helper |
| `State.conditioning_reduces_vonNeumannEntropy'` | theorem | `QITFoundation/Native/NC/Ch11/Theorem11_15.lean` | yes |
| `State.crossEnvEntropy` | def | `QITFoundation/Native/NC/Ch12/Exercise12_15.lean` | helper |
| `State.crossEnvEntropy_le_vonNeumannEntropy_add_entropyExchange_dilatedChannel` | theorem | `QITFoundation/Native/NC/Ch12/Exercise12_15.lean` | helper |
| `State.dilatedChannelComp` | def | `QITFoundation/Native/NC/Ch12/Exercise12_15.lean` | helper |
| `State.entropyExchangeComp` | def | `QITFoundation/Native/NC/Ch12/Exercise12_15.lean` | helper |
| `State.entropyExchangeComp_le_entropyExchange_add_entropyExchange` | theorem | `QITFoundation/Native/NC/Ch12/Exercise12_15.lean` | helper |
| `State.entropyExchangeComp_le_vonNeumannEntropy_add_dilatedChannelComp` | theorem | `QITFoundation/Native/NC/Ch12/Exercise12_15.lean` | helper |
| `State.entropyExchange_dilatedChannel_le_crossEnvEntropy_add_vonNeumannEntropy` | theorem | `QITFoundation/Native/NC/Ch12/Exercise12_15.lean` | helper |
| `State.entropyExchange_dilatedChannel_le_entropyExchange_add_entropyExchangeComp` | theorem | `QITFoundation/Native/NC/Ch12/Exercise12_15.lean` | helper |
| `State.entropyExchange_dilatedChannel_le_vonNeumannEntropy_add_dilatedChannelComp` | theorem | `QITFoundation/Native/NC/Ch12/Exercise12_15.lean` | helper |
| `State.entropyExchange_le_entropyExchangeComp_add_entropyExchange` | theorem | `QITFoundation/Native/NC/Ch12/Exercise12_15.lean` | helper |
| `State.entropyExchange_le_vonNeumannEntropy_add_dilatedChannel` | theorem | `QITFoundation/Native/NC/Ch12/Exercise12_15.lean` | helper |
| `State.eq_of_isPure_mix` | theorem | `QITFoundation/Native/NC/Ch11/Subadditivity.lean` | yes |
| `State.eq_tmul_of_isPure_reducedLeft` | theorem | `QITFoundation/Native/NC/Ch11/Subadditivity.lean` | helper |
| `State.holevoCQState_congr_assoc_reducedLeft` | theorem | `QITFoundation/Native/NC/Ch12/Problem12_1.lean` | yes |
| `State.holevoChi_dilatedChannel_le` | theorem | `QITFoundation/Native/NC/Ch12/Problem12_1.lean` | yes |
| `State.holevoChi_measState_eq_mutualInfo` | theorem | `QITFoundation/Native/NC/Ch12/Problem12_1.lean` | yes |
| `State.holevoChi_measState_le` | theorem | `QITFoundation/Native/NC/Ch12/Problem12_1.lean` | yes |
| `State.holevoChi_reducedLeft_le` | theorem | `QITFoundation/Native/NC/Ch12/Problem12_1.lean` | yes |
| `State.holevoChi_reducedRight_le` | theorem | `QITFoundation/Native/NC/Ch12/Problem12_1.lean` | yes |
| `State.isPure_of_vonNeumannEntropy_eq_zero` | theorem | `QITFoundation/Native/NC/Ch11/Theorem11_8.lean` | helper |
| `State.reducedLeft_dilatedChannelOnRight` | theorem | `QITFoundation/Native/NC/Ch12/CoherentInformation.lean` | yes |
| `State.tendsto_vonNeumannEntropy_of_tendsto_traceDistance` | theorem | `QITFoundation/Native/NC/Ch11/Theorem11_10.lean` | yes |
| `State.traceDistance_mix_jointly_convex` | theorem | `QITFoundation/Native/NC/Ch9/Theorem9_3.lean` | yes |
| `State.traceDistance_mix_le` | theorem | `QITFoundation/Native/NC/Ch9/Theorem9_3.lean` | yes |
| `State.vonNeumannEntropy_add_le_add'` | theorem | `QITFoundation/Native/NC/Ch11/StrongSubadditivityGeneral.lean` | yes |
| `State.vonNeumannEntropy_dilatedChannel_le_dilatedChannelComp_add_entropyExchange` | theorem | `QITFoundation/Native/NC/Ch12/Exercise12_15.lean` | helper |
| `State.vonNeumannEntropy_dilatedJoint` | theorem | `QITFoundation/Native/NC/Ch12/Exercise12_15.lean` | helper |
| `State.vonNeumannEntropy_eq_reducedLeft_of_isPure_reducedRight` | theorem | `QITFoundation/Native/NC/Ch11/Subadditivity.lean` | yes |
| `State.vonNeumannEntropy_eq_zero_iff_isPure` | theorem | `QITFoundation/Native/NC/Ch11/Theorem11_8.lean` | helper |
| `State.vonNeumannEntropy_eq_zero_of_isPure` | theorem | `QITFoundation/Native/NC/Ch11/Theorem11_8.lean` | yes |
| `State.vonNeumannEntropy_le_crossEnvEntropy_add_entropyExchange_dilatedChannel` | theorem | `QITFoundation/Native/NC/Ch12/Exercise12_15.lean` | helper |
| `State.vonNeumannEntropy_le_dilatedChannelComp_add_entropyExchangeComp` | theorem | `QITFoundation/Native/NC/Ch12/Exercise12_15.lean` | helper |
| `State.vonNeumannEntropy_le_dilatedChannel_add_entropyExchange` | theorem | `QITFoundation/Native/NC/Ch12/Exercise12_15.lean` | helper |
| `State.vonNeumannEntropy_reducedLeft_reducedLeft_dilatedJointReshape` | theorem | `QITFoundation/Native/NC/Ch12/Exercise12_15.lean` | helper |
| `State.vonNeumannEntropy_reducedLeft_reducedRight_dilatedJointReshape` | theorem | `QITFoundation/Native/NC/Ch12/Exercise12_15.lean` | helper |
| `State.vonNeumannEntropy_reducedLeft_sub_reducedRight_le` | theorem | `QITFoundation/Native/NC/Ch11/TriangleInequality.lean` | yes |
| `State.vonNeumannMutualInfo_dilatedChannelOnRight_le` | theorem | `QITFoundation/Native/NC/Ch11/Theorem11_15.lean` | helper |
| `State.vonNeumannMutualInfo_le_of_discard'` | theorem | `QITFoundation/Native/NC/Ch11/Theorem11_15.lean` | yes |
| `State.vonNeumannMutualInfo_nonneg` | theorem | `QITFoundation/Native/NC/Ch11/Subadditivity.lean` | helper |
| `isPure_reducedLeft_toState_tmul` | theorem | `QITFoundation/Native/NC/Ch2/Exercise2_74.lean` | helper |
| `isPure_reducedRight_toState_tmul` | theorem | `QITFoundation/Native/NC/Ch2/Exercise2_74.lean` | yes |
| `reducedLeft_toState_tmul` | theorem | `QITFoundation/Native/NC/Ch2/Exercise2_74.lean` | yes |
| `reducedRight_toState_tmul` | theorem | `QITFoundation/Native/NC/Ch2/Exercise2_74.lean` | yes |

Two generated `congr_simp` lemmas (`AxQM.State.mixPair.congr_simp` in Ch11/Theorem11_10, `TensorProduct.IsPurification.congr_simp` in Ch9/Theorem9_4) are declared by the native modules, have no AxQMLib counterpart to bridge, and pass the native audit.

## What fails / what is not done

- Nothing in the built targets fails.
- Not done: derivation of the C-class items (SSA/Lieb/Uhlmann-dependent) from postulates + Mathlib only; they reuse AxQMLib's non-N&C proofs.
- The native files are adapted copies, so they duplicate AxQMLib proof text; deduplication or upstreaming is open.
- neo4j-shared ingestion of v0.2.0 (incl. this branch) is a separate proposal in the neo4j-ops inbox; nothing was written to neo4j.
