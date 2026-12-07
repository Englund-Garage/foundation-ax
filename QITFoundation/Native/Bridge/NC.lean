/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QITFoundation.Native.NC
import AxQM.NC.Ch11.Exercise11_25
import AxQM.NC.Ch11.StrongSubadditivityGeneral
import AxQM.NC.Ch11.Subadditivity
import AxQM.NC.Ch11.Theorem11_10
import AxQM.NC.Ch11.Theorem11_15
import AxQM.NC.Ch11.Theorem11_6
import AxQM.NC.Ch11.Theorem11_8
import AxQM.NC.Ch11.TriangleInequality
import AxQM.NC.Ch12.CoherentInformation
import AxQM.NC.Ch12.Exercise12_15
import AxQM.NC.Ch12.Problem12_1
import AxQM.NC.Ch2.Exercise2_74
import AxQM.NC.Ch2.Exercise2_78
import AxQM.NC.Ch2.Exercise2_81
import AxQM.NC.Ch2.Problem2_2
import AxQM.NC.Ch9.Theorem9_3
import AxQM.NC.Ch9.Theorem9_4

/-!
# Bridge: native N&C re-derivations = AxQMLib N&C constants

For every non-internal constant declared in `QITFoundation.Native.NC.*` that has an AxQMLib
counterpart `AxQM.<rel>`, this file proves `@QITFoundation.Native.<rel>.{us} = @AxQM.<rel>.{us}`
by `rfl`, with explicit universe levels. Equality of the constants implies equality of their types.
(The two auto-generated `congr_simp` lemmas have no AxQMLib counterpart and are omitted.)

This module imports `AxQM.NC.*` on purpose; it lives in its own library `QITFoundationNativeBridge`
and is never imported by `QITFoundation.Native.NC`.
-/

namespace QITFoundation.Native.Bridge

/-- Bridge: `QITFoundation.Native.PureState.IsProduct` = `AxQM.PureState.IsProduct`. -/
theorem PureState.IsProduct_bridge.{u_1,u_2} :
    @QITFoundation.Native.PureState.IsProduct.{u_1,u_2} = @AxQM.PureState.IsProduct.{u_1,u_2} := rfl

/-- Bridge (frontier 22): `QITFoundation.Native.PureState.dilatedJoint_toState` = `AxQM.PureState.dilatedJoint_toState`. -/
theorem PureState.dilatedJoint_toState_bridge.{u_1,u_2,u_3} :
    @QITFoundation.Native.PureState.dilatedJoint_toState.{u_1,u_2,u_3} = @AxQM.PureState.dilatedJoint_toState.{u_1,u_2,u_3} := rfl

/-- Bridge (frontier 22): `QITFoundation.Native.PureState.dilatedJoint` = `AxQM.PureState.dilatedJoint`. -/
theorem PureState.dilatedJoint_bridge.{u_1,u_2,u_3} :
    @QITFoundation.Native.PureState.dilatedJoint.{u_1,u_2,u_3} = @AxQM.PureState.dilatedJoint.{u_1,u_2,u_3} := rfl

/-- Bridge (frontier 22): `QITFoundation.Native.PureState.exists_evolution_tmul_id_evolvePure_eq` = `AxQM.PureState.exists_evolution_tmul_id_evolvePure_eq`. -/
theorem PureState.exists_evolution_tmul_id_evolvePure_eq_bridge.{u_1,u_2} :
    @QITFoundation.Native.PureState.exists_evolution_tmul_id_evolvePure_eq.{u_1,u_2} = @AxQM.PureState.exists_evolution_tmul_id_evolvePure_eq.{u_1,u_2} := rfl

/-- Bridge: `QITFoundation.Native.PureState.isProduct_iff_isPure_reducedLeft` = `AxQM.PureState.isProduct_iff_isPure_reducedLeft`. -/
theorem PureState.isProduct_iff_isPure_reducedLeft_bridge.{u_1,u_2} :
    @QITFoundation.Native.PureState.isProduct_iff_isPure_reducedLeft.{u_1,u_2} = @AxQM.PureState.isProduct_iff_isPure_reducedLeft.{u_1,u_2} := rfl

/-- Bridge: `QITFoundation.Native.PureState.isProduct_iff_isPure_reducedRight` = `AxQM.PureState.isProduct_iff_isPure_reducedRight`. -/
theorem PureState.isProduct_iff_isPure_reducedRight_bridge.{u_1,u_2} :
    @QITFoundation.Native.PureState.isProduct_iff_isPure_reducedRight.{u_1,u_2} = @AxQM.PureState.isProduct_iff_isPure_reducedRight.{u_1,u_2} := rfl

/-- Bridge: `QITFoundation.Native.PureState.isProduct_iff_schmidtNumber_eq_one` = `AxQM.PureState.isProduct_iff_schmidtNumber_eq_one`. -/
theorem PureState.isProduct_iff_schmidtNumber_eq_one_bridge.{u_1,u_2} :
    @QITFoundation.Native.PureState.isProduct_iff_schmidtNumber_eq_one.{u_1,u_2} = @AxQM.PureState.isProduct_iff_schmidtNumber_eq_one.{u_1,u_2} := rfl

/-- Bridge: `QITFoundation.Native.PureState.schmidtNumber_eq_rank_reducedLeft` = `AxQM.PureState.schmidtNumber_eq_rank_reducedLeft`. -/
theorem PureState.schmidtNumber_eq_rank_reducedLeft_bridge.{u_1,u_2} :
    @QITFoundation.Native.PureState.schmidtNumber_eq_rank_reducedLeft.{u_1,u_2} = @AxQM.PureState.schmidtNumber_eq_rank_reducedLeft.{u_1,u_2} := rfl

/-- Bridge: `QITFoundation.Native.PureState.schmidtNumber_eq_rank_reducedRight` = `AxQM.PureState.schmidtNumber_eq_rank_reducedRight`. -/
theorem PureState.schmidtNumber_eq_rank_reducedRight_bridge.{u_1,u_2} :
    @QITFoundation.Native.PureState.schmidtNumber_eq_rank_reducedRight.{u_1,u_2} = @AxQM.PureState.schmidtNumber_eq_rank_reducedRight.{u_1,u_2} := rfl

/-- Bridge: `QITFoundation.Native.State.abs_vonNeumannEntropy_sub_le_fannes_weak` = `AxQM.State.abs_vonNeumannEntropy_sub_le_fannes_weak`. -/
theorem State.abs_vonNeumannEntropy_sub_le_fannes_weak_bridge.{u_1} :
    @QITFoundation.Native.State.abs_vonNeumannEntropy_sub_le_fannes_weak.{u_1} = @AxQM.State.abs_vonNeumannEntropy_sub_le_fannes_weak.{u_1} := rfl

/-- Bridge: `QITFoundation.Native.State.abs_vonNeumannEntropy_sub_le_fannes` = `AxQM.State.abs_vonNeumannEntropy_sub_le_fannes`. -/
theorem State.abs_vonNeumannEntropy_sub_le_fannes_bridge.{u_1} :
    @QITFoundation.Native.State.abs_vonNeumannEntropy_sub_le_fannes.{u_1} = @AxQM.State.abs_vonNeumannEntropy_sub_le_fannes.{u_1} := rfl

/-- Bridge: `QITFoundation.Native.State.coherentInfoComp_le_vonNeumannEntropy` = `AxQM.State.coherentInfoComp_le_vonNeumannEntropy`. -/
theorem State.coherentInfoComp_le_vonNeumannEntropy_bridge.{u_1,u_2,u_3} :
    @QITFoundation.Native.State.coherentInfoComp_le_vonNeumannEntropy.{u_1,u_2,u_3} = @AxQM.State.coherentInfoComp_le_vonNeumannEntropy.{u_1,u_2,u_3} := rfl

/-- Bridge: `QITFoundation.Native.State.coherentInfoComp` = `AxQM.State.coherentInfoComp`. -/
theorem State.coherentInfoComp_bridge.{u_1,u_2,u_3} :
    @QITFoundation.Native.State.coherentInfoComp.{u_1,u_2,u_3} = @AxQM.State.coherentInfoComp.{u_1,u_2,u_3} := rfl

/-- Bridge: `QITFoundation.Native.State.coherentInfoOfState_dilatedChannelOnRight_le` = `AxQM.State.coherentInfoOfState_dilatedChannelOnRight_le`. -/
theorem State.coherentInfoOfState_dilatedChannelOnRight_le_bridge.{u_1,u_2,u_3} :
    @QITFoundation.Native.State.coherentInfoOfState_dilatedChannelOnRight_le.{u_1,u_2,u_3} = @AxQM.State.coherentInfoOfState_dilatedChannelOnRight_le.{u_1,u_2,u_3} := rfl

/-- Bridge (frontier 22): `QITFoundation.Native.State.coherentInfo_le_vonNeumannEntropy` = `AxQM.State.coherentInfo_le_vonNeumannEntropy`. -/
theorem State.coherentInfo_le_vonNeumannEntropy_bridge.{u_1,u_2} :
    @QITFoundation.Native.State.coherentInfo_le_vonNeumannEntropy.{u_1,u_2} = @AxQM.State.coherentInfo_le_vonNeumannEntropy.{u_1,u_2} := rfl

/-- Bridge (frontier 22): `QITFoundation.Native.State.coherentInfo` = `AxQM.State.coherentInfo`. -/
theorem State.coherentInfo_bridge.{u_1,u_2} :
    @QITFoundation.Native.State.coherentInfo.{u_1,u_2} = @AxQM.State.coherentInfo.{u_1,u_2} := rfl

/-- Bridge (frontier 22): `QITFoundation.Native.State.condVonNeumannEntropy_concave` = `AxQM.State.condVonNeumannEntropy_concave`. -/
theorem State.condVonNeumannEntropy_concave_bridge.{u_1,u_2,u_3} :
    @QITFoundation.Native.State.condVonNeumannEntropy_concave.{u_1,u_2,u_3} = @AxQM.State.condVonNeumannEntropy_concave.{u_1,u_2,u_3} := rfl

/-- Bridge: `QITFoundation.Native.State.conditioning_reduces_vonNeumannEntropy'` = `AxQM.State.conditioning_reduces_vonNeumannEntropy'`. -/
theorem State.conditioning_reduces_vonNeumannEntropy'_bridge.{u_1,u_2,u_3} :
    @QITFoundation.Native.State.conditioning_reduces_vonNeumannEntropy'.{u_1,u_2,u_3} = @AxQM.State.conditioning_reduces_vonNeumannEntropy'.{u_1,u_2,u_3} := rfl

/-- Bridge: `QITFoundation.Native.State.crossEnvEntropy_le_vonNeumannEntropy_add_entropyExchange_dilatedChannel` = `AxQM.State.crossEnvEntropy_le_vonNeumannEntropy_add_entropyExchange_dilatedChannel`. -/
theorem State.crossEnvEntropy_le_vonNeumannEntropy_add_entropyExchange_dilatedChannel_bridge.{u_1,u_2,u_3} :
    @QITFoundation.Native.State.crossEnvEntropy_le_vonNeumannEntropy_add_entropyExchange_dilatedChannel.{u_1,u_2,u_3} = @AxQM.State.crossEnvEntropy_le_vonNeumannEntropy_add_entropyExchange_dilatedChannel.{u_1,u_2,u_3} := rfl

/-- Bridge: `QITFoundation.Native.State.crossEnvEntropy` = `AxQM.State.crossEnvEntropy`. -/
theorem State.crossEnvEntropy_bridge.{u_1,u_2,u_3} :
    @QITFoundation.Native.State.crossEnvEntropy.{u_1,u_2,u_3} = @AxQM.State.crossEnvEntropy.{u_1,u_2,u_3} := rfl

/-- Bridge (frontier 22): `QITFoundation.Native.State.dilatedChannel.eq_1` = `AxQM.State.dilatedChannel.eq_1`. -/
theorem State.dilatedChannel.eq_1_bridge.{u_2,u_3} :
    @QITFoundation.Native.State.dilatedChannel.eq_1.{u_2,u_3} = @AxQM.State.dilatedChannel.eq_1.{u_2,u_3} := rfl

/-- Bridge: `QITFoundation.Native.State.dilatedChannelComp` = `AxQM.State.dilatedChannelComp`. -/
theorem State.dilatedChannelComp_bridge.{u_1,u_2,u_3} :
    @QITFoundation.Native.State.dilatedChannelComp.{u_1,u_2,u_3} = @AxQM.State.dilatedChannelComp.{u_1,u_2,u_3} := rfl

/-- Bridge (frontier 22): `QITFoundation.Native.State.dilatedChannelOnRight` = `AxQM.State.dilatedChannelOnRight`. -/
theorem State.dilatedChannelOnRight_bridge.{u_1,u_2,u_3} :
    @QITFoundation.Native.State.dilatedChannelOnRight.{u_1,u_2,u_3} = @AxQM.State.dilatedChannelOnRight.{u_1,u_2,u_3} := rfl

/-- Bridge (frontier 22): `QITFoundation.Native.State.dilatedChannel` = `AxQM.State.dilatedChannel`. -/
theorem State.dilatedChannel_bridge.{u_2,u_3} :
    @QITFoundation.Native.State.dilatedChannel.{u_2,u_3} = @AxQM.State.dilatedChannel.{u_2,u_3} := rfl

/-- Bridge (frontier 22): `QITFoundation.Native.State.dilatedJoint` = `AxQM.State.dilatedJoint`. -/
theorem State.dilatedJoint_bridge.{u_1,u_2,u_3} :
    @QITFoundation.Native.State.dilatedJoint.{u_1,u_2,u_3} = @AxQM.State.dilatedJoint.{u_1,u_2,u_3} := rfl

/-- Bridge (frontier 22): `QITFoundation.Native.State.dilationEnv` = `AxQM.State.dilationEnv`. -/
theorem State.dilationEnv_bridge.{u_1,u_2} :
    @QITFoundation.Native.State.dilationEnv.{u_1,u_2} = @AxQM.State.dilationEnv.{u_1,u_2} := rfl

/-- Bridge: `QITFoundation.Native.State.entropyExchangeComp_le_entropyExchange_add_entropyExchange` = `AxQM.State.entropyExchangeComp_le_entropyExchange_add_entropyExchange`. -/
theorem State.entropyExchangeComp_le_entropyExchange_add_entropyExchange_bridge.{u_1,u_2,u_3} :
    @QITFoundation.Native.State.entropyExchangeComp_le_entropyExchange_add_entropyExchange.{u_1,u_2,u_3} = @AxQM.State.entropyExchangeComp_le_entropyExchange_add_entropyExchange.{u_1,u_2,u_3} := rfl

/-- Bridge: `QITFoundation.Native.State.entropyExchangeComp_le_vonNeumannEntropy_add_dilatedChannelComp` = `AxQM.State.entropyExchangeComp_le_vonNeumannEntropy_add_dilatedChannelComp`. -/
theorem State.entropyExchangeComp_le_vonNeumannEntropy_add_dilatedChannelComp_bridge.{u_1,u_2,u_3} :
    @QITFoundation.Native.State.entropyExchangeComp_le_vonNeumannEntropy_add_dilatedChannelComp.{u_1,u_2,u_3} = @AxQM.State.entropyExchangeComp_le_vonNeumannEntropy_add_dilatedChannelComp.{u_1,u_2,u_3} := rfl

/-- Bridge: `QITFoundation.Native.State.entropyExchangeComp` = `AxQM.State.entropyExchangeComp`. -/
theorem State.entropyExchangeComp_bridge.{u_1,u_2,u_3} :
    @QITFoundation.Native.State.entropyExchangeComp.{u_1,u_2,u_3} = @AxQM.State.entropyExchangeComp.{u_1,u_2,u_3} := rfl

/-- Bridge: `QITFoundation.Native.State.entropyExchange_dilatedChannel_le_crossEnvEntropy_add_vonNeumannEntropy` = `AxQM.State.entropyExchange_dilatedChannel_le_crossEnvEntropy_add_vonNeumannEntropy`. -/
theorem State.entropyExchange_dilatedChannel_le_crossEnvEntropy_add_vonNeumannEntropy_bridge.{u_1,u_2,u_3} :
    @QITFoundation.Native.State.entropyExchange_dilatedChannel_le_crossEnvEntropy_add_vonNeumannEntropy.{u_1,u_2,u_3} = @AxQM.State.entropyExchange_dilatedChannel_le_crossEnvEntropy_add_vonNeumannEntropy.{u_1,u_2,u_3} := rfl

/-- Bridge: `QITFoundation.Native.State.entropyExchange_dilatedChannel_le_entropyExchange_add_entropyExchangeComp` = `AxQM.State.entropyExchange_dilatedChannel_le_entropyExchange_add_entropyExchangeComp`. -/
theorem State.entropyExchange_dilatedChannel_le_entropyExchange_add_entropyExchangeComp_bridge.{u_1,u_2,u_3} :
    @QITFoundation.Native.State.entropyExchange_dilatedChannel_le_entropyExchange_add_entropyExchangeComp.{u_1,u_2,u_3} = @AxQM.State.entropyExchange_dilatedChannel_le_entropyExchange_add_entropyExchangeComp.{u_1,u_2,u_3} := rfl

/-- Bridge: `QITFoundation.Native.State.entropyExchange_dilatedChannel_le_vonNeumannEntropy_add_dilatedChannelComp` = `AxQM.State.entropyExchange_dilatedChannel_le_vonNeumannEntropy_add_dilatedChannelComp`. -/
theorem State.entropyExchange_dilatedChannel_le_vonNeumannEntropy_add_dilatedChannelComp_bridge.{u_1,u_2,u_3} :
    @QITFoundation.Native.State.entropyExchange_dilatedChannel_le_vonNeumannEntropy_add_dilatedChannelComp.{u_1,u_2,u_3} = @AxQM.State.entropyExchange_dilatedChannel_le_vonNeumannEntropy_add_dilatedChannelComp.{u_1,u_2,u_3} := rfl

/-- Bridge (frontier 22): `QITFoundation.Native.State.entropyExchange_eq_vonNeumannEntropy_dilationEnv` = `AxQM.State.entropyExchange_eq_vonNeumannEntropy_dilationEnv`. -/
theorem State.entropyExchange_eq_vonNeumannEntropy_dilationEnv_bridge.{u_1,u_2} :
    @QITFoundation.Native.State.entropyExchange_eq_vonNeumannEntropy_dilationEnv.{u_1,u_2} = @AxQM.State.entropyExchange_eq_vonNeumannEntropy_dilationEnv.{u_1,u_2} := rfl

/-- Bridge: `QITFoundation.Native.State.entropyExchange_le_entropyExchangeComp_add_entropyExchange` = `AxQM.State.entropyExchange_le_entropyExchangeComp_add_entropyExchange`. -/
theorem State.entropyExchange_le_entropyExchangeComp_add_entropyExchange_bridge.{u_1,u_2,u_3} :
    @QITFoundation.Native.State.entropyExchange_le_entropyExchangeComp_add_entropyExchange.{u_1,u_2,u_3} = @AxQM.State.entropyExchange_le_entropyExchangeComp_add_entropyExchange.{u_1,u_2,u_3} := rfl

/-- Bridge: `QITFoundation.Native.State.entropyExchange_le_vonNeumannEntropy_add_dilatedChannel` = `AxQM.State.entropyExchange_le_vonNeumannEntropy_add_dilatedChannel`. -/
theorem State.entropyExchange_le_vonNeumannEntropy_add_dilatedChannel_bridge.{u_1,u_2} :
    @QITFoundation.Native.State.entropyExchange_le_vonNeumannEntropy_add_dilatedChannel.{u_1,u_2} = @AxQM.State.entropyExchange_le_vonNeumannEntropy_add_dilatedChannel.{u_1,u_2} := rfl

/-- Bridge (frontier 22): `QITFoundation.Native.State.entropyExchange` = `AxQM.State.entropyExchange`. -/
theorem State.entropyExchange_bridge.{u_1,u_2} :
    @QITFoundation.Native.State.entropyExchange.{u_1,u_2} = @AxQM.State.entropyExchange.{u_1,u_2} := rfl

/-- Bridge: `QITFoundation.Native.State.eq_of_isPure_mix` = `AxQM.State.eq_of_isPure_mix`. -/
theorem State.eq_of_isPure_mix_bridge.{u_1,u_2} :
    @QITFoundation.Native.State.eq_of_isPure_mix.{u_1,u_2} = @AxQM.State.eq_of_isPure_mix.{u_1,u_2} := rfl

/-- Bridge: `QITFoundation.Native.State.eq_tmul_of_isPure_reducedLeft` = `AxQM.State.eq_tmul_of_isPure_reducedLeft`. -/
theorem State.eq_tmul_of_isPure_reducedLeft_bridge.{u_1,u_2} :
    @QITFoundation.Native.State.eq_tmul_of_isPure_reducedLeft.{u_1,u_2} = @AxQM.State.eq_tmul_of_isPure_reducedLeft.{u_1,u_2} := rfl

/-- Bridge (frontier 22): `QITFoundation.Native.State.eq_tmul_of_isPure_reducedRight` = `AxQM.State.eq_tmul_of_isPure_reducedRight`. -/
theorem State.eq_tmul_of_isPure_reducedRight_bridge.{u_1,u_2} :
    @QITFoundation.Native.State.eq_tmul_of_isPure_reducedRight.{u_1,u_2} = @AxQM.State.eq_tmul_of_isPure_reducedRight.{u_1,u_2} := rfl

/-- Bridge: `QITFoundation.Native.State.holevoCQState_congr_assoc_reducedLeft` = `AxQM.State.holevoCQState_congr_assoc_reducedLeft`. -/
theorem State.holevoCQState_congr_assoc_reducedLeft_bridge.{u_1,u_2,u_3} :
    @QITFoundation.Native.State.holevoCQState_congr_assoc_reducedLeft.{u_1,u_2,u_3} = @AxQM.State.holevoCQState_congr_assoc_reducedLeft.{u_1,u_2,u_3} := rfl

/-- Bridge: `QITFoundation.Native.State.holevoChi_dilatedChannel_le` = `AxQM.State.holevoChi_dilatedChannel_le`. -/
theorem State.holevoChi_dilatedChannel_le_bridge.{u_2,u_3,u_4} :
    @QITFoundation.Native.State.holevoChi_dilatedChannel_le.{u_2,u_3,u_4} = @AxQM.State.holevoChi_dilatedChannel_le.{u_2,u_3,u_4} := rfl

/-- Bridge: `QITFoundation.Native.State.holevoChi_measState_eq_mutualInfo` = `AxQM.State.holevoChi_measState_eq_mutualInfo`. -/
theorem State.holevoChi_measState_eq_mutualInfo_bridge.{u_2,u_3,u_4} :
    @QITFoundation.Native.State.holevoChi_measState_eq_mutualInfo.{u_2,u_3,u_4} = @AxQM.State.holevoChi_measState_eq_mutualInfo.{u_2,u_3,u_4} := rfl

/-- Bridge: `QITFoundation.Native.State.holevoChi_measState_le` = `AxQM.State.holevoChi_measState_le`. -/
theorem State.holevoChi_measState_le_bridge.{u_2,u_3} :
    @QITFoundation.Native.State.holevoChi_measState_le.{u_2,u_3} = @AxQM.State.holevoChi_measState_le.{u_2,u_3} := rfl

/-- Bridge: `QITFoundation.Native.State.holevoChi_reducedLeft_le` = `AxQM.State.holevoChi_reducedLeft_le`. -/
theorem State.holevoChi_reducedLeft_le_bridge.{u_1,u_2,u_3} :
    @QITFoundation.Native.State.holevoChi_reducedLeft_le.{u_1,u_2,u_3} = @AxQM.State.holevoChi_reducedLeft_le.{u_1,u_2,u_3} := rfl

/-- Bridge: `QITFoundation.Native.State.holevoChi_reducedRight_le` = `AxQM.State.holevoChi_reducedRight_le`. -/
theorem State.holevoChi_reducedRight_le_bridge.{u_1,u_2,u_3} :
    @QITFoundation.Native.State.holevoChi_reducedRight_le.{u_1,u_2,u_3} = @AxQM.State.holevoChi_reducedRight_le.{u_1,u_2,u_3} := rfl

/-- Bridge (frontier 22): `QITFoundation.Native.State.isGreatest_norm_overlap_purification` = `AxQM.State.isGreatest_norm_overlap_purification`. -/
theorem State.isGreatest_norm_overlap_purification_bridge.{u_1} :
    @QITFoundation.Native.State.isGreatest_norm_overlap_purification.{u_1} = @AxQM.State.isGreatest_norm_overlap_purification.{u_1} := rfl

/-- Bridge: `QITFoundation.Native.State.isPure_of_vonNeumannEntropy_eq_zero` = `AxQM.State.isPure_of_vonNeumannEntropy_eq_zero`. -/
theorem State.isPure_of_vonNeumannEntropy_eq_zero_bridge.{u_1} :
    @QITFoundation.Native.State.isPure_of_vonNeumannEntropy_eq_zero.{u_1} = @AxQM.State.isPure_of_vonNeumannEntropy_eq_zero.{u_1} := rfl

/-- Bridge: `QITFoundation.Native.State.reducedLeft_dilatedChannelOnRight` = `AxQM.State.reducedLeft_dilatedChannelOnRight`. -/
theorem State.reducedLeft_dilatedChannelOnRight_bridge.{u_1,u_2,u_3} :
    @QITFoundation.Native.State.reducedLeft_dilatedChannelOnRight.{u_1,u_2,u_3} = @AxQM.State.reducedLeft_dilatedChannelOnRight.{u_1,u_2,u_3} := rfl

/-- Bridge (frontier 22): `QITFoundation.Native.State.reducedLeft_dilatedJoint` = `AxQM.State.reducedLeft_dilatedJoint`. -/
theorem State.reducedLeft_dilatedJoint_bridge.{u_1,u_2,u_3} :
    @QITFoundation.Native.State.reducedLeft_dilatedJoint.{u_1,u_2,u_3} = @AxQM.State.reducedLeft_dilatedJoint.{u_1,u_2,u_3} := rfl

/-- Bridge (frontier 22): `QITFoundation.Native.State.reducedRight_dilatedChannelOnRight` = `AxQM.State.reducedRight_dilatedChannelOnRight`. -/
theorem State.reducedRight_dilatedChannelOnRight_bridge.{u_1,u_2,u_3} :
    @QITFoundation.Native.State.reducedRight_dilatedChannelOnRight.{u_1,u_2,u_3} = @AxQM.State.reducedRight_dilatedChannelOnRight.{u_1,u_2,u_3} := rfl

/-- Bridge (frontier 22): `QITFoundation.Native.State.reducedRight_dilatedJoint` = `AxQM.State.reducedRight_dilatedJoint`. -/
theorem State.reducedRight_dilatedJoint_bridge.{u_1,u_2,u_3} :
    @QITFoundation.Native.State.reducedRight_dilatedJoint.{u_1,u_2,u_3} = @AxQM.State.reducedRight_dilatedJoint.{u_1,u_2,u_3} := rfl

/-- Bridge: `QITFoundation.Native.State.tendsto_vonNeumannEntropy_of_tendsto_traceDistance` = `AxQM.State.tendsto_vonNeumannEntropy_of_tendsto_traceDistance`. -/
theorem State.tendsto_vonNeumannEntropy_of_tendsto_traceDistance_bridge.{u_1,u_2} :
    @QITFoundation.Native.State.tendsto_vonNeumannEntropy_of_tendsto_traceDistance.{u_1,u_2} = @AxQM.State.tendsto_vonNeumannEntropy_of_tendsto_traceDistance.{u_1,u_2} := rfl

/-- Bridge: `QITFoundation.Native.State.traceDistance_mix_jointly_convex` = `AxQM.State.traceDistance_mix_jointly_convex`. -/
theorem State.traceDistance_mix_jointly_convex_bridge.{u_1,u_2} :
    @QITFoundation.Native.State.traceDistance_mix_jointly_convex.{u_1,u_2} = @AxQM.State.traceDistance_mix_jointly_convex.{u_1,u_2} := rfl

/-- Bridge: `QITFoundation.Native.State.traceDistance_mix_le` = `AxQM.State.traceDistance_mix_le`. -/
theorem State.traceDistance_mix_le_bridge.{u_1,u_2} :
    @QITFoundation.Native.State.traceDistance_mix_le.{u_1,u_2} = @AxQM.State.traceDistance_mix_le.{u_1,u_2} := rfl

/-- Bridge: `QITFoundation.Native.State.vonNeumannEntropy_add_le_add'` = `AxQM.State.vonNeumannEntropy_add_le_add'`. -/
theorem State.vonNeumannEntropy_add_le_add'_bridge.{u_1,u_2,u_3} :
    @QITFoundation.Native.State.vonNeumannEntropy_add_le_add'.{u_1,u_2,u_3} = @AxQM.State.vonNeumannEntropy_add_le_add'.{u_1,u_2,u_3} := rfl

/-- Bridge: `QITFoundation.Native.State.vonNeumannEntropy_dilatedChannel_le_dilatedChannelComp_add_entropyExchange` = `AxQM.State.vonNeumannEntropy_dilatedChannel_le_dilatedChannelComp_add_entropyExchange`. -/
theorem State.vonNeumannEntropy_dilatedChannel_le_dilatedChannelComp_add_entropyExchange_bridge.{u_1,u_2,u_3} :
    @QITFoundation.Native.State.vonNeumannEntropy_dilatedChannel_le_dilatedChannelComp_add_entropyExchange.{u_1,u_2,u_3} = @AxQM.State.vonNeumannEntropy_dilatedChannel_le_dilatedChannelComp_add_entropyExchange.{u_1,u_2,u_3} := rfl

/-- Bridge: `QITFoundation.Native.State.vonNeumannEntropy_dilatedJoint` = `AxQM.State.vonNeumannEntropy_dilatedJoint`. -/
theorem State.vonNeumannEntropy_dilatedJoint_bridge.{u_1,u_2,u_3} :
    @QITFoundation.Native.State.vonNeumannEntropy_dilatedJoint.{u_1,u_2,u_3} = @AxQM.State.vonNeumannEntropy_dilatedJoint.{u_1,u_2,u_3} := rfl

/-- Bridge: `QITFoundation.Native.State.vonNeumannEntropy_eq_reducedLeft_of_isPure_reducedRight` = `AxQM.State.vonNeumannEntropy_eq_reducedLeft_of_isPure_reducedRight`. -/
theorem State.vonNeumannEntropy_eq_reducedLeft_of_isPure_reducedRight_bridge.{u_1,u_2} :
    @QITFoundation.Native.State.vonNeumannEntropy_eq_reducedLeft_of_isPure_reducedRight.{u_1,u_2} = @AxQM.State.vonNeumannEntropy_eq_reducedLeft_of_isPure_reducedRight.{u_1,u_2} := rfl

/-- Bridge: `QITFoundation.Native.State.vonNeumannEntropy_eq_zero_iff_isPure` = `AxQM.State.vonNeumannEntropy_eq_zero_iff_isPure`. -/
theorem State.vonNeumannEntropy_eq_zero_iff_isPure_bridge.{u_1} :
    @QITFoundation.Native.State.vonNeumannEntropy_eq_zero_iff_isPure.{u_1} = @AxQM.State.vonNeumannEntropy_eq_zero_iff_isPure.{u_1} := rfl

/-- Bridge: `QITFoundation.Native.State.vonNeumannEntropy_eq_zero_of_isPure` = `AxQM.State.vonNeumannEntropy_eq_zero_of_isPure`. -/
theorem State.vonNeumannEntropy_eq_zero_of_isPure_bridge.{u_1} :
    @QITFoundation.Native.State.vonNeumannEntropy_eq_zero_of_isPure.{u_1} = @AxQM.State.vonNeumannEntropy_eq_zero_of_isPure.{u_1} := rfl

/-- Bridge: `QITFoundation.Native.State.vonNeumannEntropy_le_crossEnvEntropy_add_entropyExchange_dilatedChannel` = `AxQM.State.vonNeumannEntropy_le_crossEnvEntropy_add_entropyExchange_dilatedChannel`. -/
theorem State.vonNeumannEntropy_le_crossEnvEntropy_add_entropyExchange_dilatedChannel_bridge.{u_1,u_2,u_3} :
    @QITFoundation.Native.State.vonNeumannEntropy_le_crossEnvEntropy_add_entropyExchange_dilatedChannel.{u_1,u_2,u_3} = @AxQM.State.vonNeumannEntropy_le_crossEnvEntropy_add_entropyExchange_dilatedChannel.{u_1,u_2,u_3} := rfl

/-- Bridge: `QITFoundation.Native.State.vonNeumannEntropy_le_dilatedChannelComp_add_entropyExchangeComp` = `AxQM.State.vonNeumannEntropy_le_dilatedChannelComp_add_entropyExchangeComp`. -/
theorem State.vonNeumannEntropy_le_dilatedChannelComp_add_entropyExchangeComp_bridge.{u_1,u_2,u_3} :
    @QITFoundation.Native.State.vonNeumannEntropy_le_dilatedChannelComp_add_entropyExchangeComp.{u_1,u_2,u_3} = @AxQM.State.vonNeumannEntropy_le_dilatedChannelComp_add_entropyExchangeComp.{u_1,u_2,u_3} := rfl

/-- Bridge: `QITFoundation.Native.State.vonNeumannEntropy_le_dilatedChannel_add_entropyExchange` = `AxQM.State.vonNeumannEntropy_le_dilatedChannel_add_entropyExchange`. -/
theorem State.vonNeumannEntropy_le_dilatedChannel_add_entropyExchange_bridge.{u_1,u_2} :
    @QITFoundation.Native.State.vonNeumannEntropy_le_dilatedChannel_add_entropyExchange.{u_1,u_2} = @AxQM.State.vonNeumannEntropy_le_dilatedChannel_add_entropyExchange.{u_1,u_2} := rfl

/-- Bridge (frontier 22): `QITFoundation.Native.State.vonNeumannEntropy_le_reducedLeft_add_reducedRight` = `AxQM.State.vonNeumannEntropy_le_reducedLeft_add_reducedRight`. -/
theorem State.vonNeumannEntropy_le_reducedLeft_add_reducedRight_bridge.{u_1,u_2} :
    @QITFoundation.Native.State.vonNeumannEntropy_le_reducedLeft_add_reducedRight.{u_1,u_2} = @AxQM.State.vonNeumannEntropy_le_reducedLeft_add_reducedRight.{u_1,u_2} := rfl

/-- Bridge (frontier 22): `QITFoundation.Native.State.vonNeumannEntropy_mix_le'` = `AxQM.State.vonNeumannEntropy_mix_le'`. -/
theorem State.vonNeumannEntropy_mix_le'_bridge.{u_1,u_2} :
    @QITFoundation.Native.State.vonNeumannEntropy_mix_le'.{u_1,u_2} = @AxQM.State.vonNeumannEntropy_mix_le'.{u_1,u_2} := rfl

/-- Bridge: `QITFoundation.Native.State.vonNeumannEntropy_reducedLeft_reducedLeft_dilatedJointReshape` = `AxQM.State.vonNeumannEntropy_reducedLeft_reducedLeft_dilatedJointReshape`. -/
theorem State.vonNeumannEntropy_reducedLeft_reducedLeft_dilatedJointReshape_bridge.{u_1,u_2,u_3} :
    @QITFoundation.Native.State.vonNeumannEntropy_reducedLeft_reducedLeft_dilatedJointReshape.{u_1,u_2,u_3} = @AxQM.State.vonNeumannEntropy_reducedLeft_reducedLeft_dilatedJointReshape.{u_1,u_2,u_3} := rfl

/-- Bridge: `QITFoundation.Native.State.vonNeumannEntropy_reducedLeft_reducedRight_dilatedJointReshape` = `AxQM.State.vonNeumannEntropy_reducedLeft_reducedRight_dilatedJointReshape`. -/
theorem State.vonNeumannEntropy_reducedLeft_reducedRight_dilatedJointReshape_bridge.{u_1,u_2,u_3} :
    @QITFoundation.Native.State.vonNeumannEntropy_reducedLeft_reducedRight_dilatedJointReshape.{u_1,u_2,u_3} = @AxQM.State.vonNeumannEntropy_reducedLeft_reducedRight_dilatedJointReshape.{u_1,u_2,u_3} := rfl

/-- Bridge: `QITFoundation.Native.State.vonNeumannEntropy_reducedLeft_sub_reducedRight_le` = `AxQM.State.vonNeumannEntropy_reducedLeft_sub_reducedRight_le`. -/
theorem State.vonNeumannEntropy_reducedLeft_sub_reducedRight_le_bridge.{u_1,u_2} :
    @QITFoundation.Native.State.vonNeumannEntropy_reducedLeft_sub_reducedRight_le.{u_1,u_2} = @AxQM.State.vonNeumannEntropy_reducedLeft_sub_reducedRight_le.{u_1,u_2} := rfl

/-- Bridge (frontier 22): `QITFoundation.Native.State.vonNeumannEntropy_reducedRight_sub_reducedLeft_le` = `AxQM.State.vonNeumannEntropy_reducedRight_sub_reducedLeft_le`. -/
theorem State.vonNeumannEntropy_reducedRight_sub_reducedLeft_le_bridge.{u_1,u_2} :
    @QITFoundation.Native.State.vonNeumannEntropy_reducedRight_sub_reducedLeft_le.{u_1,u_2} = @AxQM.State.vonNeumannEntropy_reducedRight_sub_reducedLeft_le.{u_1,u_2} := rfl

/-- Bridge: `QITFoundation.Native.State.vonNeumannMutualInfo_dilatedChannelOnRight_le` = `AxQM.State.vonNeumannMutualInfo_dilatedChannelOnRight_le`. -/
theorem State.vonNeumannMutualInfo_dilatedChannelOnRight_le_bridge.{u_1,u_2,u_3} :
    @QITFoundation.Native.State.vonNeumannMutualInfo_dilatedChannelOnRight_le.{u_1,u_2,u_3} = @AxQM.State.vonNeumannMutualInfo_dilatedChannelOnRight_le.{u_1,u_2,u_3} := rfl

/-- Bridge: `QITFoundation.Native.State.vonNeumannMutualInfo_le_of_discard'` = `AxQM.State.vonNeumannMutualInfo_le_of_discard'`. -/
theorem State.vonNeumannMutualInfo_le_of_discard'_bridge.{u_1,u_2,u_3} :
    @QITFoundation.Native.State.vonNeumannMutualInfo_le_of_discard'.{u_1,u_2,u_3} = @AxQM.State.vonNeumannMutualInfo_le_of_discard'.{u_1,u_2,u_3} := rfl

/-- Bridge: `QITFoundation.Native.State.vonNeumannMutualInfo_nonneg` = `AxQM.State.vonNeumannMutualInfo_nonneg`. -/
theorem State.vonNeumannMutualInfo_nonneg_bridge.{u_1,u_2} :
    @QITFoundation.Native.State.vonNeumannMutualInfo_nonneg.{u_1,u_2} = @AxQM.State.vonNeumannMutualInfo_nonneg.{u_1,u_2} := rfl

/-- Bridge (frontier 22): `QITFoundation.Native.holevoBound_of_chi_monotone` = `AxQM.holevoBound_of_chi_monotone`. -/
theorem holevoBound_of_chi_monotone_bridge.{u_2,u_3} :
    @QITFoundation.Native.holevoBound_of_chi_monotone.{u_2,u_3} = @AxQM.holevoBound_of_chi_monotone.{u_2,u_3} := rfl

/-- Bridge: `QITFoundation.Native.isPure_reducedLeft_toState_tmul` = `AxQM.isPure_reducedLeft_toState_tmul`. -/
theorem isPure_reducedLeft_toState_tmul_bridge.{u_1,u_2} :
    @QITFoundation.Native.isPure_reducedLeft_toState_tmul.{u_1,u_2} = @AxQM.isPure_reducedLeft_toState_tmul.{u_1,u_2} := rfl

/-- Bridge: `QITFoundation.Native.isPure_reducedRight_toState_tmul` = `AxQM.isPure_reducedRight_toState_tmul`. -/
theorem isPure_reducedRight_toState_tmul_bridge.{u_1,u_2} :
    @QITFoundation.Native.isPure_reducedRight_toState_tmul.{u_1,u_2} = @AxQM.isPure_reducedRight_toState_tmul.{u_1,u_2} := rfl

/-- Bridge: `QITFoundation.Native.reducedLeft_toState_tmul` = `AxQM.reducedLeft_toState_tmul`. -/
theorem reducedLeft_toState_tmul_bridge.{u_1,u_2} :
    @QITFoundation.Native.reducedLeft_toState_tmul.{u_1,u_2} = @AxQM.reducedLeft_toState_tmul.{u_1,u_2} := rfl

/-- Bridge: `QITFoundation.Native.reducedRight_toState_tmul` = `AxQM.reducedRight_toState_tmul`. -/
theorem reducedRight_toState_tmul_bridge.{u_1,u_2} :
    @QITFoundation.Native.reducedRight_toState_tmul.{u_1,u_2} = @AxQM.reducedRight_toState_tmul.{u_1,u_2} := rfl

end QITFoundation.Native.Bridge
