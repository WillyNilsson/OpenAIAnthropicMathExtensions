#!/usr/bin/env python3
"""Prepare certXiv preview input and a source-pinned declaration catalog.

No authentication, account action, preview request, or publication is performed.
"""
import hashlib
import json
import re
from pathlib import Path

import jsonschema

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent/'conditional-current'
CACHE=HERE.parent/'policy-source-cache'
HEAD='48c7d9b547d6457355599e21167b38c0153d98e4'
PACKAGE='a2a2cc90023c8fedb901b88ae35fc538cce8dfdf'
TEX_PATH='publication/venue-prep-2026-12-14/hexagon/paper.tex'
PDF_PATH='publication/venue-prep-2026-12-14/hexagon/paper.pdf'

def sha(b):return hashlib.sha256(b).hexdigest()
def dump(name,d):(HERE/name).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')

def main():
 t=(ROOT/TEX_PATH).read_text(); bib=(ROOT/'REFERENCES.bib').read_text()
 assert sha(t.encode())=='f46a0dfa15736524ad0b4274c19d7ea7c7bc058c75411c8b7c4d281e59a94488'
 assert sha((ROOT/PDF_PATH).read_bytes())=='9e6ae3964747453577d7764332361e8ff0c9141287cd5098bc2300b8ed8d4e12'
 groups=json.loads((ROOT/'formal/CLAIMS.json').read_text())
 v=json.loads((ROOT/'results/formal/verification.json').read_text())
 aud={x['name']:x for x in v['audited_declarations']}
 names=[n for g in groups for n in g['declarations']]
 assert len(groups)==19 and len(names)==61 and len(set(names))==61
 assert all(n in aud for n in names)
 assert all(sha((ROOT/'formal'/p).read_bytes())==h for p,h in v['release_sources'].items())
 allowed={'propext','Classical.choice','Quot.sound'}
 assert all(set(aud[n]['axioms'])<=allowed for n in names)
 def span(start,end):
  a=t.index(start);return t[a:t.index(end,a)].rstrip()
 def para(start):return span(start,'\n\n')
 def equation(tag):
  b=t.index('\\tag{'+str(tag)+'}');a=t.rfind('\\[',0,b);c=t.index('\\]',b)+2;return t[a:c]
 q1=span('\\textbf{Theorem 1','\n\nFor every prescribed')
 qsharp=para('For every prescribed')
 qzero=para('The bound is strict when')
 qpetz=span('\\textbf{Theorem 2','\n\n\\textbf{Proof.}')
 qentropy=span('\\textbf{Proposition 3','\n\n\\textbf{Proof.}')
 qcut=span('\\textbf{Theorem 4','\n\n\\textbf{Proof.}')
 faithful=['Finite-dimensional tripartite complex density matrix, positive definite on its entire ambient space and of trace one.','Actual partial traces and matrix logarithms, natural-log normalization, and b the logarithm of the global spectral condition number.']
 network=['A nonempty finite lattice of product-basis subsystem cuts closed under union and intersection, with the stated fixed terminals and helper systems.','The matrix supplied to the named physical theorem is the faithful trace-one top marginal, and b is its actual logarithmic condition width.','The strong-subadditivity deficits are at most a nonnegative epsilon. Transport to a possibly singular ambient state uses the separately mapped ambient covariance theorem.']
 no_comments='\n'.join(re.split(r'(?<!\\)%',line,1)[0] for line in t.splitlines())
 maps=[]
 def claim(key,statement,quote,decl,deps=(),assumptions=(),background=()):
  assert decl in aud
  assert quote in t and quote in no_comments and len(quote.encode())<=1024,(key,len(quote.encode()))
  assert set(aud[decl]['axioms'])<=allowed
  m={'key':key,'statement':statement,'quote':quote,'dependencies':list(deps),'declaration':decl,'assumptions':list(assumptions),'references':[],'background':list(background),'invalidated_by':'A counterexample satisfying all stated hypotheses, a failed encoded prerequisite, or a mismatch between the named declaration and this manuscript claim would require correction.'}
  if t.count(quote)>1:m['occurrence']=1
  maps.append(m)
 prefix='EntropyFluctuation.ConditionalTraceMass.'
 claim('ci.reference_mass','The exponential conditional reference of an actual faithful tripartite state has trace at most one.',equation(2),prefix+'conditionalReference_trace_le_one',assumptions=faithful,background=['LiebRuskai1973','Ruskai2002'])
 claim('ci.second_moment','For the actual conditional information operator, Q <= kappa(2b) I.',q1,prefix+'conditional_second_moment_spectral',['ci.reference_mass'],faithful,['BertaSeshadreesanWilde2015'])
 claim('ci.variance','The centered conditional-information variance obeys V <= kappa(2b) I - I^2.',q1,prefix+'conditional_variance_spectral',['ci.second_moment'],faithful)
 claim('ci.sharpness_second','For every b>0, no smaller uniform coefficient than kappa(2b) bounds Q/I over finite dimensions; the counterexamples are actual faithful compatible states of exactly that width.',qsharp,'EntropyFluctuation.Sharpness.exists_quantum_secondMoment_violation',['ci.second_moment'],['Prescribed b>0 and any coefficient strictly smaller than kappa(2b).','Dimensions may vary; no finite positive-information equality state is asserted.'])
 claim('ci.sharpness_variance','The same coefficient is optimal uniformly for V/I, using actual faithful states of exactly the prescribed positive width.',qsharp,'EntropyFluctuation.Sharpness.exists_quantum_variance_violation',['ci.variance'],['Prescribed b>0 and any coefficient strictly smaller than kappa(2b).','Optimality is over finite dimensions, not attainment at one fixed dimension.'])
 claim('ci.zero_width','At zero global logarithmic condition width, I, Q and V vanish.',qzero,prefix+'conditional_zero_width',assumptions=faithful+['b=0.'])
 claim('ci.strict_second','At positive conditional information the finite-state second-moment bound is strict.',qzero,prefix+'conditional_second_moment_spectral_strict',['ci.second_moment'],faithful+['I>0.'])
 claim('ci.petz_moment','For each t>0, the positive Petz moment against the exponential conditional reference satisfies P_t <= 1 + A_t(2b) I.',qpetz,prefix+'conditional_petz_moment_spectral',['ci.reference_mass'],faithful+['t>0; this is the specified Petz reference moment, not an optimized Renyi conditional mutual information.'],['SasonVerdu2016'])
 claim('ci.petz_optimal','For each prescribed b>0 and t>0, A_t(2b) is the smallest dimension-uniform coefficient for the stated Petz moment.',qpetz,'EntropyFluctuation.Sharpness.exists_quantum_positiveMoment_violation',['ci.petz_moment'],['b>0 and t>0, with finite dimensions allowed to vary.'])
 claim('entropy.saturation','Saturation of a valid real affine entropy inequality forces the corresponding centered information-vector combination to vanish, including singular states.',qentropy,'EntropyFluctuation.AmplitudeConstraints.active_entropy_constraint_posSemidef',assumptions=['An actual positive semidefinite trace-one state on the stated finite systems.','The real affine entropy inequality is valid for every state on those systems and is saturated at the given state.'])
 claim('ssa.saturation','Exact strong-subadditivity saturation gives the actual conditional information-vector identity without a faithfulness hypothesis.',para('Proposition 3 is formalized'),'EntropyFluctuation.ConditionalTraceMass.conditional_vector_exact_posSemidef',['entropy.saturation'],['Finite-dimensional positive semidefinite trace-one tripartite state with zero conditional mutual information.'],['HaydenJozsaPetzWinter2004'])
 claim('cuts.reconstruction','For vectors on a finite distributive lattice with modular defect bounded by delta, the explicit Birkhoff reconstruction has error at most (k_X-1)_+ delta.',qcut,'EntropyFluctuation.LatticeStability.finite_distributive_error',['ci.variance'],['Finite distributive lattice and vectors in a normed additive commutative group.','The norm of every modular defect is at most delta; equation (12) supplies this prerequisite for the physical cut application.'],['CompanionNetwork2026'])
 claim('cuts.low_rank','The physical vectors from the faithful top state have approximants in one real space of dimension at most h+1, with error at most (k_X-1)_+ sqrt(kappa(2b) epsilon).',qcut,'EntropyFluctuation.CanonicalCuts.physical_low_rank_approximation',['cuts.reconstruction'],network)
 claim('cuts.covariance_tail','For the real Gram matrix of vectors on a finite distributive lattice, the eigenvalue tail beyond m+1 is at most delta^2 times the sum of (k_X-1)_+^2.',equation(14),'EntropyFluctuation.CovarianceTail.finite_distributive_covariance_tail',['cuts.reconstruction'],['Finite distributive lattice and vectors in the stated real inner product space.','Every modular defect has norm at most delta; in the physical application delta^2 = kappa(2b) epsilon follows from equation (12).','m counts join irreducibles, and the formal covariance tail is the actual Gram eigenvalue tail.'])
 claim('cuts.imaginary_covariance','The imaginary covariance and corresponding mean commutator obey equation (15); operator-norm commutativity is not asserted.',equation(15),'EntropyFluctuation.CanonicalCuts.physical_imaginary_covariance',['ci.variance'],network)
 claim('cuts.nonuniform_certificate','Local entropy deficits give the nonuniform squared reconstruction bound in equation (16).',equation(16),'EntropyFluctuation.CanonicalCuts.physical_nonuniform_certificate',['ci.variance'],network)
 claim('cuts.gaussian_minimum','The explicitly coupled Gaussian fields satisfy the minimum-tail comparison in equation (17). This is not an operational quantum network central-limit theorem.',equation(17),'EntropyFluctuation.CanonicalCuts.physical_gaussian_minimum_comparison',['cuts.reconstruction'],network+['0<alpha<1; a real Gaussian process with the specified covariance and coupling.'])
 claim('cuts.minimum_cut','Minimizing the reconstructed model over ideals is equivalent to the stated finite directed-cut optimization.',para('Each sample of the model minimum'),'EntropyFluctuation.IdealMinCut.ideal_minimizes_iff_cut_minimizes',assumptions=['The finite poset and real ideal weights specified in the construction.','The edge penalty M is strictly greater than the total absolute weight, as required by the named theorem.'],background=['PicardQueyranne1980'])
 claim('cuts.ambient_transport','The complex information-vector covariance for two subsystems of a common top marginal is unchanged when both are embedded in a larger positive semidefinite state.',para('Theorem 4 and the estimates'),'EntropyFluctuation.TensorSubsystems.ambient_information_covariance',assumptions=['Finite product-basis factorizations for the top subsystem and its two subsystems.','The ambient matrix is positive semidefinite; this covariance identity does not require ambient faithfulness.'])
 keys={m['key'] for m in maps};assert len(keys)==len(maps)
 def visit(k,path):
  assert k not in path,'cyclic claim dependencies'
  for dep in next(m for m in maps if m['key']==k)['dependencies']:
   assert dep in keys;visit(dep,path+[k])
 for k in keys:visit(k,[])
 bibkeys=set(re.findall(r'@\w+\{([^,]+),',bib))
 assert all(set(m['references']+m['background'])<=bibkeys for m in maps)
 abstract_md=(ROOT/'publication/manuscript_source.md').read_text().split('# Abstract\n\n',1)[1].split('\n\n# 1.',1)[0]
 abstract_tex=t.split('\\section{Abstract}\\label{abstract}\n\n',1)[1].split('\n\n\\section{1.',1)[0]
 normal=lambda s:' '.join(s.replace('\\(','$').replace('\\)','$').split())
 assert normal(abstract_tex)==normal(abstract_md)
 payload={'title':'A sharp spectral bound for conditional information fluctuations','authors':['Willy Nilsson'],'author_affiliation':'Independent researcher','author_orcid':'0009-0001-8081-528X','abstract':abstract_md,'primary_category':'quant-ph','requested_tcb':'TCB-0','submitter_track':'independent_or_student','license_url':'https://creativecommons.org/licenses/by/4.0/','source_repo_url':'https://github.com/WillyNilsson/conditional-information-fluctuations','pdf_path':PDF_PATH,'pdf_commit':PACKAGE,'manuscript_text':t,'bibtex_text':bib,'claim_mappings':maps,'keywords':['conditional mutual information','quantum information','spectral bounds','information variance','Lean 4'],'plain_summary':'The paper gives a sharp spectral bound on fluctuations of conditional information in finite quantum states and constructs states proving that the coefficient cannot be improved uniformly over dimensions. It connects this bound to stability of entropy constraints and to a precisely defined Gaussian model of network-cut fluctuations.','ai_provenance':{'models':['ChatGPT','Lean 4.33.1','Mathlib','QICLean'],'human_role':'Willy Nilsson directed and coordinated the research and authorized publication. ChatGPT performed the mathematical development, formalization, implementation, internal review and writing. Mathlib and QICLean contributions remain separately credited. No independent human proof audit is claimed.'},'prior_venue_note':'This work was released as public source in WillyNilsson/conditional-information-fluctuations and as research/entropy-fluctuation-rigidity in OpenAIAnthropicMathExtensions. A certXiv form was prepared but has not been submitted; a Hexagon candidate was prepared but has not been submitted. No Palomar registration has been made. This is the initial external article deposit. The thermal-information article cited in the bibliography is a distinct work.'}
 api=json.loads((CACHE/'certxiv-openapi.json').read_text())
 schema=api['components']['schemas']['SubmitRequestPreview']
 jsonschema.Draft202012Validator(schema).validate(payload)
 dump('certxiv-preview-payload.json',payload);dump('certxiv-claim-mappings.json',maps)
 catalog={'source_commit':HEAD,'reviewed_attachment_commit':PACKAGE,'registry_path':'formal/CLAIMS.json','claim_groups':19,'principal_declarations':61,'evidence_boundary':'Author mapping and source-bound audited declaration types; no certXiv tier or individual venue check is preassigned.','groups':groups,'declarations':[aud[n] for n in names],'supplementary_mapped_declarations':[aud[n] for n in sorted({m['declaration'] for m in maps}-set(names))],'latest_hosted_run':'https://github.com/WillyNilsson/conditional-information-fluctuations/actions/runs/49326705933','historical_type_receipt_sha256':sha((ROOT/'results/formal/verification.json').read_bytes()),'all_126_release_source_hashes_match':True,'excluded_from_formal_registry':['Section 7 illustrative counterexample asymptotics and fixed-dimension continuity.'],'not_claimed':['An operational quantum-network central-limit theorem.','The unrestricted seven-site asymptotic capacity formula.','Independent human expert review, novelty guarantee, or venue acceptance.']}
 dump('conditional-claim-catalog.json',catalog)
 checks={'source_commit':HEAD,'reviewed_attachment_commit':PACKAGE,'payload_schema':'SubmitRequestPreview','schema_url':'https://certxiv.org/api/openapi.json','schema_document_sha256':sha((CACHE/'certxiv-openapi.json').read_bytes()),'schema_validation':'passed','selected_author_mappings':len(maps),'all_quotes_found_outside_comments':True,'quote_occurrences':{m['key']:t.count(m['quote']) for m in maps},'claim_dependency_graph_acyclic':True,'bibliography_keys_valid':True,'abstract_matches_exact_tex_after_inline_math_and_whitespace_normalization':True,'article_license_url':payload['license_url'],'repository_root_license_files':[],'repository_license_not_inferred_from_article_license':True,'paper_tex_sha256':sha(t.encode()),'paper_pdf_sha256':sha((ROOT/PDF_PATH).read_bytes()),'bibliography_sha256':sha(bib.encode()),'formal_registry_sha256':sha((ROOT/'formal/CLAIMS.json').read_bytes()),'principal_declarations':61,'claim_groups':19,'all_126_release_source_hashes_match':True,'terms_accepted_field_present':False,'account_credentials_or_private_identity_fields_present':False,'preview_called':False,'submission_performed':False,'pdf_commit_pins_attachment_only':True,'new_article_replay_commit_field_in_schema':False}
 dump('metadata-validation.json',checks)
 print(json.dumps({'schema_validation':'passed','mappings':len(maps),'principal_declarations':61,'claim_groups':19,'payload_bytes':(HERE/'certxiv-preview-payload.json').stat().st_size,'terms_accepted_omitted':True},indent=2))

if __name__=='__main__':main()
